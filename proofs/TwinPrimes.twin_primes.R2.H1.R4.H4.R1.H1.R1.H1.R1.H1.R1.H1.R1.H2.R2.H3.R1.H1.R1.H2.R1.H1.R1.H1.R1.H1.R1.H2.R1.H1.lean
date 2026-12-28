import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace TailCoveredDispersionLibrary
noncomputable section
/-!
Bound the nonzero Fourier terms in the covered range.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate

namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/-!
Bound the nonzero contribution when the inner modulus is one.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
private def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

/-- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

/-- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx


private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring

/-- The global mean has logarithm exponent exactly one less than the order. -/
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)

/-- Real-endpoint form, uniform in `x`, with the order kept explicit. -/
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))

/-- Every fixed integral moment has a global logarithmic bound. -/
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx

/-- Unrestricted second moment with logarithm exponent `k² - 1`. -/
theorem sum_fouvryTau_sq_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2) ≤
      x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast fouvryTau_sq_le k n
    _ ≤ _ := sum_fouvryTau_le_real (by nlinarith) hx

/-- The coefficient square sum required by dispersion, for arbitrary finite
support and signed coefficients dominated by the actual divisor function. -/
theorem sum_alpha_sq_le_fouvryTau {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊x⌋₊) (α : ℕ → ℝ)
    (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ S, (fouvryTau k n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (α n)) (hα n hn) 2
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_fouvryTau_sq_le_real hk hx

/-- Direct dyadic alpha payment; the constant is independent of the scale,
the finite support, and the coefficients. -/
theorem sum_alpha_sq_dyadic_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * M)
    (α : ℕ → ℝ) (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ 2 * M * (1 + Real.log (2 * M)) ^ (k ^ 2 - 1) := by
  apply sum_alpha_sq_le_fouvryTau hk (by linarith : 1 ≤ 2 * M) S _ α hα
  intro n hn
  have h := hS n hn
  apply mem_Ioc.mpr
  constructor
  · have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  · exact Nat.le_floor h.2
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
private def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
private def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Set.Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
private def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
private def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
theorem scaledDyadicCutoffSchwartz_apply
    (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring

theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)

theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)

theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)

private def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2

theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
private def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
theorem scaledDyadicCutoff_poisson_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M D : ℝ, 0 < M → 0 < D → ∀ b : ℝ,
      ‖(∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
          (M / D) • (𝓕 dyadicCutoffSchwartz) 0‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  refine ⟨C, hC, fun M D hM hD b ↦ ?_⟩
  rw [scaledDyadicCutoff_poisson_mainTerm hM hD]
  exact (hbound (M / D) (div_pos hM hD) (b / D)).2
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def progressionMass (N : Finset ℕ) (β : ℕ → ℝ) (a : ℤ) (q m : ℕ) : ℝ :=
  ∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then β n else 0
private def coprimeMass (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q then β n else 0
private def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
private def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
private def signedError (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, c q * bilinearDiscrepancy M N α β a q
private def progressionRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * progressionMass N β a q m else 0
private def principalRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * coprimeMass N β q / (q.totient : ℝ) else 0
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
theorem progressionMass_eq_zero_of_not_coprime
    (N : Finset ℕ) (β : ℕ → ℝ) {a : ℤ} {q m : ℕ}
    (ha : Int.gcd a q = 1) (hm : ¬m.Coprime q) :
    progressionMass N β a q m = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  exact if_neg (fun h => hm (coprime_of_product_congruent ha h).1)
theorem sum_coprime_product_factor (N : Finset ℕ) (α β : ℕ → ℝ) (m q : ℕ) :
    (∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) =
      if m.Coprime q then α m * coprimeMass N β q else 0 := by
  by_cases hm : m.Coprime q
  · simp only [Nat.coprime_mul_iff_left, Nat.Coprime, hm, true_and, ite_true,
      coprimeMass, Finset.mul_sum, mul_ite, mul_zero]
  · simp [Nat.coprime_mul_iff_left, hm]
theorem bilinearDiscrepancy_eq_rows
    (M N : Finset ℕ) (α β : ℕ → ℝ) {a : ℤ} {q : ℕ}
    (ha : Int.gcd a q = 1) :
    bilinearDiscrepancy M N α β a q =
      ∑ m ∈ M, α m * (if m.Coprime q then
        progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ)
        else 0) := by
  have hp (m : ℕ) :
      (∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) =
        α m * progressionMass N β a q m := by
    simp [progressionMass, Finset.mul_sum, mul_ite]
  simp_rw [bilinearDiscrepancy, hp, sum_coprime_product_factor]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.Coprime q
  · simp only [if_pos hm]
    ring
  · simp [hm, progressionMass_eq_zero_of_not_coprime N β ha hm]
theorem signedError_eq_rows
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a =
      ∑ m ∈ M, α m * (progressionRow N Q β c a m - principalRow N Q β c a m) := by
  calc
    _ = ∑ q ∈ reducedModuli Q a, ∑ m ∈ M, α m *
        (if m.Coprime q then c q *
          (progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ))
          else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [bilinearDiscrepancy_eq_rows M N α β (Finset.mem_filter.mp hq).2,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold progressionRow principalRow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hm : m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm, sub_self]
private def dispersionW (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m ^ 2
private def dispersionV (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m * principalRow N Q β c a m
private def dispersionU (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * principalRow N Q β c a m ^ 2
theorem dispersion_identity
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    (∑ m ∈ S, w m * (progressionRow N Q β c a m - principalRow N Q β c a m) ^ 2) =
      dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
        dispersionU S N Q w β c a := by
  unfold dispersionW dispersionV dispersionU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring
theorem signedError_sq_le_dispersion
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW M N Q (fun _ => 1) β c a -
          2 * dispersionV M N Q (fun _ => 1) β c a +
          dispersionU M N Q (fun _ => 1) β c a) := by
  rw [signedError_eq_rows, ← dispersion_identity]
  simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq M α
    (fun m => progressionRow N Q β c a m - principalRow N Q β c a m)
theorem signedError_sq_le_smoothed_dispersion
    (M S N Q : Finset ℕ) (α β c w : ℕ → ℝ) (a : ℤ)
    (hMS : M ⊆ S) (hw : ∀ m ∈ S, 0 ≤ w m) (hmajor : ∀ m ∈ M, 1 ≤ w m) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
          dispersionU S N Q w β c a) := by
  apply (signedError_sq_le_dispersion M N Q α β c a).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← dispersion_identity, ← dispersion_identity]
  apply (Finset.sum_le_sum (s := M) (fun m hm =>
    mul_le_mul_of_nonneg_right (hmajor m hm) (sq_nonneg _))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg hMS
    (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h
theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]
theorem coprime_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) :
    (∑ m ∈ S, if m.Coprime q then w m else 0) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m then w m else 0 := by
  calc
    _ = ∑ m ∈ S,
        (∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) *
          w m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← coprime_indicator_eq_moebius hq]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
private theorem weighted_row_product
    (S Q : Finset ℕ) (w : ℕ → ℝ) (F G : ℕ → ℕ → ℝ) :
    (∑ m ∈ S, w m * (∑ q ∈ Q, F q m) * (∑ r ∈ Q, G r m)) =
      ∑ q ∈ Q, ∑ r ∈ Q, ∑ m ∈ S, w m * F q m * G r m := by
  simp_rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem dispersionU_eq_double_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionU S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
          coprimeMass N β q * coprimeMass N β r *
            ∑ m ∈ S, if m.Coprime (q * r) then w m else 0 := by
  unfold dispersionU principalRow
  simp_rw [pow_two, ← mul_assoc]
  rw [weighted_row_product]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Nat.coprime_mul_iff_right]
  by_cases hq : m.Coprime q <;> by_cases hr : m.Coprime r
  all_goals
    simp only [Nat.Coprime] at hq hr ⊢
    simp [hq, hr, div_eq_mul_inv, mul_inv_rev]
    <;> ring
theorem dispersionV_eq_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionV S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          ∑ n ∈ N, β n * ∑ m ∈ S,
            if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
              then w m else 0 := by
  unfold dispersionV progressionRow principalRow
  rw [weighted_row_product]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  have ha : Int.gcd a q = 1 := (Finset.mem_filter.mp hq).2
  calc
    _ = ∑ m ∈ S, ∑ n ∈ N,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          (β n * (if n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a then w m else 0)) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · rw [if_pos hm]
        unfold progressionMass
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hmn : Int.ModEq q ((m : ℤ) * n) a
        · have hn : n.Coprime q := (coprime_of_product_congruent ha hmn).2
          by_cases hr : m.Coprime r
          · have hc : n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a := ⟨hn, hr, hmn⟩
            simp only [if_pos hmn, if_pos hr, if_pos hc]
            ring
          · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a) := fun h => hr h.2.1
            simp only [if_pos hmn, if_neg hr, if_neg hc, mul_zero]
        · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a) := fun h => hmn h.2.2
          simp only [if_neg hmn, if_neg hc, mul_zero, zero_mul]
      · rw [if_neg hm, mul_zero, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro n _
        have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
            Int.ModEq q ((m : ℤ) * n) a) :=
          fun h => hm (coprime_of_product_congruent ha h.2.2).1
        simp only [if_neg hc, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum, Finset.mul_sum]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimeCount -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def coprimePrefix (H q : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 H, if m.Coprime q then 1 else 0
theorem coprimePrefix_eq_divisor_sum (H : ℕ) {q : ℕ} (hq : q ≠ 0) :
    coprimePrefix H q =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (H / d : ℕ) := by
  rw [coprimePrefix, coprime_weight_eq_moebius (Ioc 0 H) (fun _ => 1) hq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]
theorem coprimePrefix_period (q : ℕ) :
    coprimePrefix q q = (q.totient : ℝ) := by
  have hI : Ioc 0 q = Ico 1 (1 + q) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold coprimePrefix
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter, hI]
  simp [Nat.filter_coprime_Ico_eq_totient]
theorem moebius_density {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (q.totient : ℝ) / (q : ℝ) := by
  rw [← coprimePrefix_period, coprimePrefix_eq_divisor_sum q hq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp
private def uModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
    coprimeMass N β q * coprimeMass N β r
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))

theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
private def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
theorem scaledDyadicCutoff_finset_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      |(∑ m ∈ S, if Int.ModEq q (m : ℤ) a then scaledDyadicCutoff M m else 0) -
          (M / q) * dyadicCutoffMass| ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_poisson_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq a ↦ ?_⟩
  have h := hbound M q hM (by exact_mod_cast hq) a
  rw [← scaledDyadicCutoff_finset_progression_eq_tsum hM S hS hq a] at h
  apply (Complex.abs_re_le_norm _).trans h |>.trans_eq'
  congr 1
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, dyadicCutoffMass]
theorem scaledDyadicCutoff_finset_multiples_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ d : ℕ, 0 < d →
      |(∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS d hd ↦ ?_⟩
  simpa only [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
    using hbound M hM S hS d hd 0
theorem scaledDyadicCutoff_finset_coprime_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, q ≠ 0 →
      |(∑ m ∈ S, if m.Coprime q then scaledDyadicCutoff M m else 0) -
          (M * dyadicCutoffMass) * (q.totient : ℝ) / q| ≤ C * q.divisors.card := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_multiples_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq ↦ ?_⟩
  calc
    _ = |∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := by
      rw [coprime_weight_eq_moebius S _ hq, mul_div_assoc, ← moebius_density hq,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, C := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu (hbound M hM S hS d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]
theorem exists_progression_for_divisor_congruence {q d n : ℕ}
    (hd : d.Coprime q) (hn : n.Coprime q) (a : ℤ) :
    ∃ b : ℤ, ∀ m : ℕ,
      (d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a) ↔ Int.ModEq (q * d : ℕ) (m : ℤ) b := by
  obtain ⟨y, hy⟩ := Int.mod_coprime (Nat.coprime_mul_iff_left.mpr ⟨hd, hn⟩)
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  let b : ℤ := d * y * a
  have hb : Int.ModEq q (b * n) a := by
    simpa only [b, Nat.cast_mul, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm]
      using hy.mul_right a
  have hb0 : Int.ModEq d b 0 := Int.modEq_zero_iff_dvd.mpr ⟨y * a, by dsimp [b]; ring⟩
  refine ⟨b, fun m ↦ ?_⟩
  have hc : Int.ModEq q ((m : ℤ) * n) a ↔ Int.ModEq q (m : ℤ) b := by
    constructor
    · intro h
      have h' := (h.trans hb.symm).mul_right v
      have hm' : Int.ModEq q ((m : ℤ) * n * v) m := by
        simpa only [mul_assoc, mul_one] using hv.mul_left (m : ℤ)
      have hb' : Int.ModEq q (b * n * v) b := by
        simpa only [mul_assoc, mul_one] using hv.mul_left b
      exact hm'.symm.trans (h'.trans hb')
    · intro h
      exact (h.mul_right n).trans hb
  have hd' : d ∣ m ↔ Int.ModEq d (m : ℤ) b := by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hb0.symm, fun h ↦ h.trans hb0⟩
  rw [hc, hd', and_comm]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hd.symm)
theorem scaledDyadicCutoff_finset_divisor_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q d n : ℕ, 0 < q → 0 < d → d.Coprime q → n.Coprime q → ∀ a : ℤ,
      |(∑ m ∈ S,
          if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) / d| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q d n hq hd hdq hn a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_progression_for_divisor_congruence hdq hn a
  have h := hbound M hM S hS (q * d) (Nat.mul_pos hq hd) b
  simp_rw [← hb] at h
  have he : (M * dyadicCutoffMass / q) / d = M / (q * d : ℕ) * dyadicCutoffMass := by
    push_cast
    ring
  rw [he]
  exact h
theorem coprime_product_progression_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n : ℕ} (hr : r ≠ 0)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) =
      ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
  classical
  calc
    _ = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
      simp only [ite_and]
      exact coprime_weight_eq_moebius S
        (fun m ↦ if Int.ModEq q ((m : ℤ) * n) a then w m else 0) hr
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdq : d.Coprime q
      · simp only [if_pos hdq]
      · rw [if_neg hdq]
        have hz : (∑ m ∈ S,
            if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply if_neg
          intro hm
          exact hdq (Nat.Coprime.of_dvd_left hm.1 (coprime_of_product_congruent ha hm.2).1)
        rw [hz, mul_zero]
theorem scaledDyadicCutoff_finset_coprime_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q r n : ℕ, 0 < q → r ≠ 0 → n.Coprime q → ∀ a : ℤ, Int.gcd a q = 1 →
      |(∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
          then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d| ≤ C * r.divisors.card := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_divisor_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q r n hq hr hn a ha ↦ ?_⟩
  calc
    _ = |∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| := by
      rw [coprime_product_progression_weight_eq_moebius S _ hr ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        |(ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ r.divisors.filter (fun d ↦ d.Coprime q), C := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr, hdq⟩ := Finset.mem_filter.mp hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu
        (hbound M hM S hS q d n hq (Nat.pos_of_mem_divisors hdr) hdq hn a)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = C * (r.divisors.filter (fun d ↦ d.Coprime q)).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le r.divisors (fun d ↦ d.Coprime q)) hC.le
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFPrimeSquareMass -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
open Finset
open scoped BigOperators
private noncomputable def harmonicSum (T : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 T, (n : ℝ)⁻¹
theorem harmonicSum_le_one_add_log (T : ℕ) :
    harmonicSum T ≤ 1 + Real.log T := by
  simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log T
end MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem product_congruences_compatible {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a m : ℤ} (ha : Int.gcd a q = 1)
    (h₁ : Int.ModEq q (m * n₁) a) (h₂ : Int.ModEq r (m * n₂) a) :
    Nat.ModEq (q.gcd r) n₁ n₂ := by
  have hdq : (q.gcd r : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q r
  have hdr : (q.gcd r : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_right q r
  have hag : Int.gcd a (q.gcd r) = 1 :=
    Nat.dvd_one.mp (ha ▸ Int.gcd_dvd_gcd_of_dvd_right a hdq)
  have hcross : Int.ModEq (q.gcd r) (a * n₁) (a * n₂) := by
    have hleft := (h₂.of_dvd hdr).mul_right (n₁ : ℤ)
    have hright := (h₁.of_dvd hdq).mul_right (n₂ : ℤ)
    exact hleft.symm.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hright)
  have hgpos : (0 : ℤ) < q.gcd r := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r hq
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.gcd_comm (q.gcd r : ℤ) a, hag, Nat.cast_one, Int.ediv_one]
    using hcross.cancel_left_div_gcd hgpos
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
private def productProgressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ)
    (q r n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ S, if Int.ModEq q ((m : ℤ) * n₁) a ∧
    Int.ModEq r ((m : ℤ) * n₂) a then w m else 0
theorem productProgressionWeight_eq_zero_of_incompatible
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a : ℤ} (ha : Int.gcd a q = 1) (hc : ¬Nat.ModEq (q.gcd r) n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  exact if_neg fun h ↦ hc (product_congruences_compatible hq ha h.1 h.2)

private theorem progressionRow_eq_unrestricted (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) :
    progressionRow N Q β c a m =
      ∑ q ∈ reducedModuli Q a, c q * progressionMass N β a q m := by
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hm : m.Coprime q
  · simp only [if_pos hm]
  · rw [if_neg hm, progressionMass_eq_zero_of_not_coprime N β
      (Finset.mem_filter.mp hq).2 hm, mul_zero]

theorem dispersionW_eq_product_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if n₁.Coprime q ∧ n₂.Coprime r then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  unfold dispersionW
  simp_rw [progressionRow_eq_unrestricted, pow_two, Finset.sum_mul_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [progressionMass, mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hn : n₁.Coprime q ∧ n₂.Coprime r
  · rw [if_pos hn]
    unfold productProgressionWeight
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
    ring
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro m _
    have hc : ¬(Int.ModEq q ((m : ℤ) * n₁) a ∧
        Int.ModEq r ((m : ℤ) * n₂) a) := fun h ↦ hn
      ⟨(coprime_of_product_congruent (Finset.mem_filter.mp hq).2 h.1).2,
        (coprime_of_product_congruent (Finset.mem_filter.mp hr).2 h.2).2⟩
    split_ifs <;> simp_all
private def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
private def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
theorem productProgressionWeight_eq_crt_progression
    (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S, if Int.ModEq (q.lcm r) (m : ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0 := by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]
theorem dispersionW_eq_compatible_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  classical
  rw [dispersionW_eq_product_progression_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
  · simp only [WCompatible, hc, and_true]
  · rw [productProgressionWeight_eq_zero_of_incompatible S w
      (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
      (Finset.mem_filter.mp hq).2 hc]
    simp [WCompatible, hc]
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
private def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
theorem productProgressionWeight_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re := by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
private def smoothWMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  (M * dyadicCutoffMass) *
    ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      (c q * c r / (q.lcm r : ℝ)) *
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0
private def smoothWNonzeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    ∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then
        (c q * c r * β n₁ * β n₂) * (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re
      else 0
theorem smoothWMain_eq_compatible_sum
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWMain M N Q β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * ((M / (q.lcm r)) * dyadicCutoffMass)
          else 0 := by
  classical
  unfold smoothWMain
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  split_ifs <;> ring
theorem dispersionW_eq_smoothWMain_add_nonzeroMode
    {M : ℝ} (hM : 0 < M) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW (dyadicCutoffNatSupport M) N Q
        (fun m ↦ scaledDyadicCutoff M m) β c a =
      smoothWMain M N Q β c a + smoothWNonzeroMode M N Q β c a := by
  classical
  rw [dispersionW_eq_compatible_sum _ _ _ _ _ _ _ hQ,
    smoothWMain_eq_compatible_sum]
  unfold smoothWNonzeroMode
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : WCompatible q r n₁ n₂
  · simp only [if_pos hc]
    rw [productProgressionWeight_eq_main_add_fourier hM a
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1) hc]
    ring
  · simp only [if_neg hc, add_zero]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private theorem totient_real_prod (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_natCast, map_mul, map_sub, map_one, map_inv₀, map_prod] using h
theorem restricted_moebius_density_prod (q : ℕ) {r : ℕ} (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) =
        ∏ p ∈ r.primeFactors.filter (fun p ↦ p.Coprime q), (1 - (p : ℝ)⁻¹) := by
  let t := r.primeFactors.filter (fun p ↦ p.Coprime q)
  let k := ∏ p ∈ t, p
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hkr : k ∣ r :=
    (Finset.prod_dvd_prod_of_subset t r.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r)
  have hkq : k.Coprime q :=
    Nat.Coprime.prod_left fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub : k.divisors ⊆ r.divisors.filter (fun d ↦ d.Coprime q) := by
    intro d hd
    have hdk := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdk.trans hkr, hr⟩, hkq.of_dvd_left hdk⟩
  have hsum :
      (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) / d) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdk
    have hsf : ¬Squarefree d := by
      intro hsf
      apply hdk
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hk⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            hpd.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), hr⟩,
          (Finset.mem_filter.mp hd).2.of_dvd_left hpd⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum, moebius_density hk, totient_real_prod, Nat.primeFactors_prod ht]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact mul_div_cancel_left₀ _ hkR
theorem restricted_moebius_density {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) / q =
        ((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ)) := by
  have hfilter : r.primeFactors.filter (fun p ↦ p.Coprime q) =
      r.primeFactors \ q.primeFactors := by
    ext p
    by_cases hp : p ∈ r.primeFactors
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hp, true_and,
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd,
        Nat.mem_primeFactors_of_ne_zero hq, Nat.prime_of_mem_primeFactors hp]
    · simp [hp]
  have hprod :
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ (q * r).primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [Nat.primeFactors_mul hq hr, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd ↦ (Finset.mem_sdiff.mp hpd).2 hp),
      Finset.union_sdiff_self_eq_union]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqrR : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hphi : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  rw [restricted_moebius_density_prod q hr, hfilter]
  apply (div_eq_div_iff hqR (mul_ne_zero hphi hqrR)).mpr
  rw [totient_real_prod q, totient_real_prod (q * r)]
  calc
    _ = ((q : ℝ) * (q * r : ℕ)) *
        ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
    _ = _ := by rw [hprod]; ring
private def smoothUMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    uModulusCoefficient N β c q r *
      ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ))
private def vModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / (r.totient : ℝ)) * coprimeMass N β r
private def smoothVZeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    vModulusCoefficient N β c q r *
      (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
        ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
          (ArithmeticFunction.moebius d : ℝ) / d))
theorem smoothVZeroMode_eq_smoothUMain
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothVZeroMode M N Q β c a = smoothUMain M N Q β c a := by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have hd :
      (M * dyadicCutoffMass / q) *
          (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d) =
        (M * dyadicCutoffMass) *
          (((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ))) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, restricted_moebius_density
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1)]
  rw [hd]
  simp only [vModulusCoefficient, uModulusCoefficient, div_eq_mul_inv, mul_inv_rev]
  ring
private def smoothUErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |uModulusCoefficient N β c q r| * ((q * r).divisors.card : ℝ)
private def smoothVErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |vModulusCoefficient N β c q r| *
      coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)
theorem smoothUErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothUErrorEnvelope N Q β c a := by
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
theorem smoothVErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothVErrorEnvelope N Q β c a := by
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
theorem dispersionU_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionU S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothUErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionU_eq_double_sum]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ∑ m ∈ S, if m.Coprime (q * r) then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ)))| ≤ _
  conv_rhs => simp only [smoothUErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ |uModulusCoefficient N β c q r| * (C * ((q * r).divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (hbound M hM S hS (q * r)
          (mul_ne_zero (hQ q (Finset.mem_filter.mp hq).1)
            (hQ r (Finset.mem_filter.mp hr).1))) (abs_nonneg _)
    _ = _ := by ring
theorem dispersionV_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionV S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothVErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionV_eq_progression_sum, ← smoothVZeroMode_eq_smoothUMain M N Q β c a hQ]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        ∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d)))| ≤ _
  conv_rhs => simp only [smoothVErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  let z := (M * dyadicCutoffMass / q) *
    ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) / d
  have hinner :
      |(∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - coprimeMass N β q * z| ≤
        C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ) := by
    unfold coprimeMass
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ N, |β n *
          (∑ m ∈ S, if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (if n.Coprime q then β n else 0) * z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ N, C * (if n.Coprime q then |β n| else 0) * (r.divisors.card : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n.Coprime q
        · simp only [Nat.Coprime] at hn ⊢
          simp only [hn, true_and, if_true]
          rw [← mul_sub, abs_mul]
          calc
            _ ≤ |β n| * (C * (r.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (hbound M hM S hS q r n
                  (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
                  (hQ r (Finset.mem_filter.mp hr).1) hn a (Finset.mem_filter.mp hq).2)
                (abs_nonneg _)
            _ = _ := by ring
        · simp only [Nat.Coprime] at hn ⊢
          simp [hn]
      _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ |vModulusCoefficient N β c q r| *
        (C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = _ := by ring
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCovariance -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def betaReducedResidues (δ : ℕ) : Finset ℕ :=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)

theorem betaReducedResidues_card (δ : ℕ) :
    (betaReducedResidues δ).card = δ.totient := by
  simp only [betaReducedResidues, Nat.totient_eq_card_coprime, Nat.coprime_comm]

def betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ) (q δ b : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q ∧ Nat.ModEq δ n b then β n else 0

private theorem sum_betaReducedResidues_indicator {δ n : ℕ}
    (hδ : 0 < δ) (hn : n.Coprime δ) (z : ℝ) :
    (∑ b ∈ betaReducedResidues δ, if Nat.ModEq δ n b then z else 0) = z := by
  have hm : n % δ ∈ betaReducedResidues δ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ = 1
    rw [(Nat.mod_modEq n δ).gcd_eq, hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he' : n % δ = b := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim

theorem sum_betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ)
    {q δ : ℕ} (hδ : 0 < δ) (hdq : δ ∣ q) :
    (∑ b ∈ betaReducedResidues δ, betaResidueMass N β q δ b) =
      coprimeMass N β q := by
  unfold betaResidueMass coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · have hn' := hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn, true_and, if_true]
    exact sum_betaReducedResidues_indicator hδ (hn'.of_dvd_right hdq) _
  · simp [hn]

private theorem beta_pair_indicator {q r n₁ n₂ : ℕ}
    (hq : 0 < q) (z₁ z₂ : ℝ) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      (if n₁.Coprime q ∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0) *
      (if n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0)) =
        if WCompatible q r n₁ n₂ then z₁ * z₂ else 0 := by
  classical
  by_cases h₁ : n₁.Coprime q
  · by_cases h₂ : n₂.Coprime r
    · have h₁' := h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible, Nat.Coprime, h₁, h₂, true_and]
      by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
      · rw [if_pos hc]
        have he (b : ℕ) :
            Nat.ModEq (q.gcd r) n₁ b ↔ Nat.ModEq (q.gcd r) n₂ b :=
          ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite, mul_zero]
        exact sum_betaReducedResidues_indicator (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : Nat.ModEq (q.gcd r) n₁ b
        · have hb' : ¬Nat.ModEq (q.gcd r) n₂ b :=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂, WCompatible]
  · simp [h₁, WCompatible]

theorem compatible_beta_sum_eq_residue_products
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0) =
        ∑ b ∈ betaReducedResidues (q.gcd r),
          betaResidueMass N β q (q.gcd r) b *
          betaResidueMass N β r (q.gcd r) b := by
  classical
  simp only [betaResidueMass, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (beta_pair_indicator hq (β n₁) (β n₂)).symm

def betaCovariance (N : Finset ℕ) (β : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues (q.gcd r),
    (betaResidueMass N β q (q.gcd r) b -
      coprimeMass N β q / ((q.gcd r).totient : ℝ)) *
    (betaResidueMass N β r (q.gcd r) b -
      coprimeMass N β r / ((q.gcd r).totient : ℝ))

theorem beta_covariance_identity
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      betaResidueMass N β q (q.gcd r) b *
      betaResidueMass N β r (q.gcd r) b) -
        coprimeMass N β q * coprimeMass N β r / ((q.gcd r).totient : ℝ) =
      betaCovariance N β q r := by
  have hδ := Nat.gcd_pos_of_pos_left r hq
  have hφ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold betaCovariance
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, betaReducedResidues_card,
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_left q r),
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring
theorem totient_pair_density_eq_lcm {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q * r).totient : ℝ) /
        ((q.totient : ℝ) * (r.totient : ℝ) * (q * r : ℕ)) =
      1 / ((q.lcm r : ℝ) * ((q.gcd r).totient : ℝ)) := by
  have hφq : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)).ne'
  have hqr : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hl : (q.lcm r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr)
  have hφδ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hq))).ne'
  have ht : ((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ) =
      (q.totient : ℝ) * (r.totient : ℝ) * (q.gcd r : ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q r
  have hlcm : (q.gcd r : ℝ) * (q.lcm r : ℝ) = (q * r : ℕ) := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hφq hφr) hqr)
    (mul_ne_zero hl hφδ)).mpr
  calc
    _ = (((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ)) * (q.lcm r : ℝ) := by ring
    _ = _ := by rw [ht, mul_assoc _ (q.gcd r : ℝ), hlcm, one_mul]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H2LinnikMainMode -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private def principalZeroMode (M : ℝ) (d1 d2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass)/((d1.lcm d2:ℝ)*((d1.gcd d2).totient:ℝ))
private def centeredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
theorem coprime_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass)*((d1*d2).totient:ℝ)/(d1*d2:ℕ))/
      ((d1.totient:ℝ)*(d2.totient:ℝ)) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring
private def unitCenteredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if n1.Coprime d1 ∧ n2.Coprime d2 then centeredZeroMode M d1 d2 n1 n2 else 0
end TwinH2.Linnik
end
end
/- H2SplitBFIBoxSum -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private def bfiCellSum (P U V : Finset ℕ) (F : (ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n
theorem bfiCellSum_sub (P U V : Finset ℕ) (F G : (ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)) :
    bfiCellSum P U V F - bfiCellSum P U V G =
      bfiCellSum P U V (fun r i j p n => F r i j p n-G r i j p n) := by
  simp only [bfiCellSum,sum_sub_distrib]
private theorem sum_norm_le_card {ι : Type*} (S : Finset ι) (F : ι → ℂ) (B : ℝ)
    (h : ∀ i ∈ S, ‖F i‖ ≤ B) : ‖∑ i ∈ S, F i‖ ≤ S.card*B := by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
theorem bfiCellSum_norm (P U V : Finset ℕ) (F : (ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)) {B : ℝ}
    (h : ∀ r ∈ V, ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ P, ∀ n ∈ P, ‖F r i j p n‖ ≤ B) :
    ‖bfiCellSum P U V F‖ ≤ (V.card:ℝ)*U.card^2*P.card^2*B := by
  unfold bfiCellSum
  apply (sum_norm_le_card _ _ _ (fun r hr =>
    sum_norm_le_card _ _ _ (fun i hi =>
      sum_norm_le_card _ _ _ (fun j hj =>
        sum_norm_le_card _ _ _ (fun p hp =>
          sum_norm_le_card _ _ B (h r hr i hi j hj p hp)))))).trans_eq
  ring
end TwinH2.Linnik
end
end
/- H2LinnikZeroCovariance -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem unitCenteredZeroMode_expand (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    unitCenteredZeroMode M d1 d2 n1 n2 =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
       (if n1.Coprime d1 then (1 : ℝ) else 0)*
         (if n2.Coprime d2 then (1 : ℝ) else 0)/((d1.gcd d2).totient : ℝ)) := by
  unfold unitCenteredZeroMode centeredZeroMode WCompatible
  by_cases h1 : n1.Coprime d1 <;> by_cases h2 : n2.Coprime d2 <;>
    by_cases h3 : Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]
end TwinH2.Linnik
end
end
/- H2CommonGcdWeight -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
theorem commonHarmonic_nonneg (S : ℕ) : 0 ≤ commonHarmonic S := by
  exact sum_nonneg (fun _ _ => by positivity)
theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
theorem common_lcm_weight {q r1 r2 : ℕ}
    (hq : 0 < q) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    (q : ℝ)/((q*r1).lcm (q*r2) : ℝ) =
      (r1.gcd r2 : ℝ)/((r1 : ℝ)*r2) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hr10 : (r1 : ℝ) ≠ 0 := by positivity
  have hr20 : (r2 : ℝ) ≠ 0 := by positivity
  have hl0 : (r1.lcm r2 : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero hr1.ne' hr2.ne'
  have hm : (r1.gcd r2 : ℝ)*(r1.lcm r2 : ℝ) = (r1 : ℝ)*r2 := by
    exact_mod_cast Nat.gcd_mul_lcm r1 r2
  rw [Nat.lcm_mul_left]
  push_cast
  field_simp
  nlinarith [hm]
theorem common_gcd_pair_weight_le (q S : ℕ) (hq : 0 < q)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (commonHarmonic S)^2 * ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) := by
  have hpoint (r1 r2 : ℕ) (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2)) ≤
      ∑ h ∈ Icc 1 S, if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
    have hp1 : 0 < r1 := (mem_Icc.mp hr1).1
    have hp2 : 0 < r2 := (mem_Icc.mp hr2).1
    have hg : r1.gcd r2 ∈ Icc 1 S := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left r2 hp1,
        (Nat.gcd_le_left r2 hp1).trans (mem_Icc.mp hr1).2⟩
    have hs := single_le_sum (s := Icc 1 S)
      (f := fun h => if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0)
      (fun h hh => by have he := hE (q*h); split_ifs <;> positivity) hg
    rw [if_pos ⟨Nat.gcd_dvd_left r1 r2, Nat.gcd_dvd_right r1 r2⟩] at hs
    rw [common_lcm_weight hq hp1 hp2, Nat.gcd_mul_left]
    calc
      _ = (r1.gcd r2 : ℝ)*E (q*(r1.gcd r2))/((r1 : ℝ)*r2) := by ring
      _ ≤ _ := hs
  calc
    _ ≤ ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S, ∑ h ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      exact sum_le_sum (fun r1 hr1 => sum_le_sum (fun r2 hr2 => hpoint r1 r2 hr1 hr2))
    _ = ∑ h ∈ Icc 1 S, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      calc
        _ = ∑ r1 ∈ Icc 1 S, ∑ h ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
            if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
          apply sum_congr rfl
          intro r1 hr1
          exact sum_comm
        _ = _ := sum_comm
    _ = ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*
        (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0)^2 := by
      apply sum_congr rfl
      intro h hh
      rw [pow_two, sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro r1 hr1
      apply sum_congr rfl
      intro r2 hr2
      by_cases h1 : h ∣ r1 <;> by_cases h2 : h ∣ r2 <;>
        simp only [h1, h2, true_and, false_and, and_false, if_true, if_false,
          mul_zero, zero_mul, div_eq_mul_inv, mul_inv_rev] <;> ring
    _ ≤ ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*(commonHarmonic S/(h : ℝ))^2 := by
      apply sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (hE _))
      have hnon : 0 ≤ ∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0 := by
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      simpa only [pow_two] using mul_self_le_mul_self hnon
        (sum_one_div_multiples_le S h (mem_Icc.mp hh).1)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      have hh0 : (h : ℝ) ≠ 0 := by
        have hp : 0 < h := (mem_Icc.mp hh).1
        exact_mod_cast hp.ne'
      field_simp <;> ring
end TwinH2.Linnik
end
end
/- H2QCommonLowPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open TwinH2.Linnik
theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
end TwinH2.CommonModulusLS
end
/- H1CFourierTruncation -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def weightedDyadicMode (t : ℝ) (φ : ℤ → ℂ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else (t • (𝓕 dyadicCutoffSchwartz) (t*h)) * φ h
private theorem weightedDyadic_truncation (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ (φ : ℤ → ℂ), (∀ h, ‖φ h‖ ≤ 1) → ∀ H : ℕ,
      ‖(∑' h : ℤ, weightedDyadicMode t φ h) -
        ∑ h ∈ Icc (-(H : ℤ)) H, weightedDyadicMode t φ h‖ ≤ C/(1+t*((H : ℝ)+1))^k := by
  obtain ⟨C, hC, hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C, by positivity, ?_⟩
  intro t ht φ hφ H
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  let G (h : ℤ) := if h.natAbs ≤ H then 0 else weightedDyadicMode t φ h
  let A : ℝ := C/(1+t*((H : ℝ)+1))^k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG (h : ℤ) : ‖G h‖ ≤ A * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [G, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ)+1 ≤ |(h : ℝ)| := by
        have hi : (H : ℤ)+1 ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1+t*((H : ℝ)+1) ≤ 1+|t*(h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1+t*((H : ℝ)+1))^k ≤ (1+|t*(h : ℝ)|)^k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [G, if_neg hh, weightedDyadicMode, if_neg hne,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, poissonNonzeroDecay]
      calc
        _ ≤ t*(C/(1+|t*(h : ℝ)|)^(k+2)) :=
          (mul_le_of_le_one_right (by positivity) (hφ h)).trans
            (mul_le_mul_of_nonneg_left (hdecay (t*h)) ht.le)
        _ = (C*t/(1+|t*(h : ℝ)|)^2)/(1+|t*(h : ℝ)|)^k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(h : ℝ)|)^2)/(1+t*((H : ℝ)+1))^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by dsimp only [A]; ring
  have hnorm : Summable (fun h : ℤ => ‖G h‖) :=
    (hs.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hG
  have htail : ‖∑' h : ℤ, G h‖ ≤ 2*C/(1+t*((H : ℝ)+1))^k := by
    apply (norm_tsum_le_tsum_norm hnorm).trans
    calc
      _ ≤ ∑' h : ℤ, A * poissonNonzeroDecay t h := hnorm.tsum_le_tsum hG (hs.mul_left A)
      _ = A * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
      _ ≤ A*2 := mul_le_mul_of_nonneg_left hb hA
      _ = _ := by dsimp only [A]; ring
  let P := Icc (-(H : ℤ)) H
  let F (h : ℤ) := if h ∈ P then weightedDyadicMode t φ h else 0
  have hP (h : ℤ) : h ∈ P ↔ h.natAbs ≤ H := by
    change h ∈ Icc (-(H : ℤ)) (H : ℤ) ↔ h.natAbs ≤ H
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hF : Summable F := summable_of_ne_finset_zero (s := P) (fun h hh => by simp [F, hh])
  have hsum : (∑' h : ℤ, weightedDyadicMode t φ h) =
      (∑ h ∈ P, weightedDyadicMode t φ h) + ∑' h : ℤ, G h := by
    calc
      _ = ∑' h : ℤ, (F h + G h) := by
        apply tsum_congr
        intro h
        by_cases hh : h.natAbs ≤ H <;> simp [F, G, hP, hh]
      _ = (∑' h : ℤ, F h) + ∑' h : ℤ, G h := hF.tsum_add hnorm.of_norm
      _ = _ := by
        rw [tsum_eq_sum (s := P) (fun h hh => by simp [F, hh])]
        congr 1
        exact sum_congr rfl (fun h hh => by simp [F, hh])
  rw [hsum, add_sub_cancel_left]
  exact htail
theorem lowTailWindow_price {X M B z e : ℝ} (hX : 0 < X) (hM : 0 < M) (hB : 0 < B)
    (hsize : B ≤ 2*M*X^z) :
    X^e/2 ≤ (M/B)*((⌊X^(z+e)⌋₊ : ℝ)+1) := by
  have hb : 1/2 ≤ (M/B)*X^z := by
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hB).mpr
    linarith only [hsize]
  calc
    _ = (1/2)*X^e := by ring
    _ ≤ ((M/B)*X^z)*X^e := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hX.le _)
    _ = (M/B)*X^(z+e) := by rw [Real.rpow_add hX, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
theorem wPoissonFrequency_truncation_firstOmitted (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ (a : ℤ) (d₁ d₂ n₁ n₂ H : ℕ),
      0 < d₁ → 0 < d₂ →
      ‖(∑' h : ℤ, wPoissonFrequency M a d₁ d₂ n₁ n₂ h) -
        ∑ h ∈ Icc (-(H : ℤ)) H, wPoissonFrequency M a d₁ d₂ n₁ n₂ h‖ ≤
        C/(1+(M/(d₁.lcm d₂ : ℝ))*((H : ℝ)+1))^k := by
  obtain ⟨C,hC,hbound⟩ := weightedDyadic_truncation k
  refine ⟨C,hC,?_⟩
  intro M hM a d₁ d₂ n₁ n₂ H hd₁ hd₂
  have hB : (0 : ℝ) < d₁.lcm d₂ := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne'))
  let x := (MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.productCRTResidue
    d₁ d₂ n₁ n₂ a : ℝ)/(d₁.lcm d₂ : ℝ)
  let φ := fun h : ℤ => fourier h (x : UnitAddCircle)
  have hφ : ∀ h : ℤ, ‖φ h‖ ≤ 1 := by
    intro h
    simp only [φ, fourier_apply, Circle.norm_coe, le_refl]
  exact hbound (M/(d₁.lcm d₂ : ℝ)) (div_pos hM hB) φ hφ H
end H1LowTail
end
end
/- H1CFourierGcdSum -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def lowTailTruncatedOffDiagonal (M : ℝ) (β f : ℕ → ℂ) (H : ℕ → ℕ) : (ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :=
  fun s i j n₁ n₂ =>
    if n₁ ≠ n₂ ∧ WCompatible (s*i) (s*j) n₁ n₂ then
      β n₁*conj (β n₂)*f i*conj (f j) *
        ∑ h ∈ Icc (-(H (i.gcd j) : ℤ)) (H (i.gcd j) : ℤ),
          wPoissonFrequency M (-2) (s*i) (s*j) n₁ n₂ h
    else 0
end H1LowTail
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate
open H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TailBalancedFourier

private theorem cutoff_eq (x v r s κ : ℝ) (g : ℕ) :
    ⌊x^(v+2*(r-log g/log x)+(s+log g/log x)-1+κ/100)⌋₊ =
      ⌊x^(v+2*r+s-log g/log x-1+κ/100)⌋₊ := by
  rw [show v+2*(r-log g/log x)+(s+log g/log x)-1+κ/100=v+2*r+s-log g/log x-1+κ/100 by ring]

theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
private theorem printed_frequency (M : ℝ) (c : ℕ→ℕ→ℕ→ℕ→ℤ)
    (hc : ∀ d e n k, WCompatible d e n k→
      Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))
    {d e n k : ℕ} (hd : 0<d) (he : 0<e) (h : WCompatible d e n k) (j : ℤ) :
    wPoissonFrequency M (-2) d e n k j =
      let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
      let D:ℝ:=d.lcm e;
      if j=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*j)*
        fourier j ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle) := by
  have hb : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
      fun u => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ) := by
    funext u
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  have hp := wPhase_circle_eq_of_modEq (Nat.lcm_pos hd he)
    (((productCRTResidue_spec (-2) h).2.2 _).mp (hc d e n k h))
  simp only [wPoissonFrequency,dyadicCutoffPoissonRemainder,SchwartzMap.fourier_coe,hb,hp]

private theorem printed_sum (M : ℝ) (P U V : Finset ℕ) (β f : ℕ→ℂ) (H : ℕ→ℕ)
    (c : ℕ→ℕ→ℕ→ℕ→ℤ)
    (hc : ∀ d e n k, WCompatible d e n k→
      Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))
    (hU : ∀ i∈U,0< i) (hV : ∀ q∈V,0<q) :
    let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
    let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
    let F(d e n k:ℕ)(h:ℤ):ℂ:=
      let D:ℝ:=d.lcm e
      if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
        fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle)
    let J(i j:ℕ):ℤ:=(H (i.gcd j):ℤ)
    bfiCellSum P U V (lowTailTruncatedOffDiagonal M β f H) = (∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
   β n*conj (β k)*f i*conj (f j)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0) := by
  intro R b F J
  unfold bfiCellSum
  refine sum_congr rfl fun q hq=>sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>
    sum_congr rfl fun n _=>sum_congr rfl fun k _=>?_
  change (if n≠k∧R (q*i) (q*j) n k then
    β n*conj (β k)*f i*conj (f j)*∑ a∈Icc (-J i j) (J i j),
      wPoissonFrequency M (-2) (q*i) (q*j) n k a else 0) = _
  split_ifs with h
  · congr 1
    exact sum_congr rfl fun a _=>printed_frequency M c hc
      (Nat.mul_pos (hV q hq) (hU i hi)) (Nat.mul_pos (hV q hq) (hU j hj)) h.2 a
  · rfl

private theorem bump_coe : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
    fun u => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ) := by
  funext u
  simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
private theorem crt_spec (d e n k : ℕ) (h : n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k) :
    Int.ModEq d (productCRTResidue d e n k (-2)*n) (-2) ∧
      Int.ModEq e (productCRTResidue d e n k (-2)*k) (-2) :=
  ⟨(productCRTResidue_spec (-2) h).1,(productCRTResidue_spec (-2) h).2.1⟩

end TailBalancedFourier
/- H1CZeroModeExact -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedZeroMode_eq_covariance (P : Finset ℕ) (β : ℕ → ℝ) (M : ℝ)
    {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁ * β n₂ * unitCenteredZeroMode M q r n₁ n₂) =
      (M*dyadicCutoffMass/(q.lcm r : ℝ)) * betaCovariance P β q r := by
  let L := M*dyadicCutoffMass/(q.lcm r : ℝ)
  let h := ((q.gcd r).totient : ℝ)
  let U : ℕ → ℝ := fun n => if n.Coprime q then β n else 0
  let V : ℕ → ℝ := fun n => if n.Coprime r then β n else 0
  let C : ℕ → ℕ → ℝ := fun n₁ n₂ => if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0
  have hpoint (n₁ n₂ : ℕ) :
      β n₁ * β n₂ * unitCenteredZeroMode M q r n₁ n₂ =
        L * (C n₁ n₂ - U n₁ * V n₂ / h) := by
    rw [unitCenteredZeroMode_expand]
    unfold L C U V h
    split_ifs <;> ring
  simp_rw [hpoint]
  calc
    _ = L * ((∑ n₁ ∈ P, ∑ n₂ ∈ P, C n₁ n₂) -
          (∑ n₁ ∈ P, U n₁)*(∑ n₂ ∈ P, V n₂)/h) := by
      simp only [← mul_sum, sum_sub_distrib, ← sum_div, ← sum_mul]
    _ = _ := by
      unfold C U V h
      rw [compatible_beta_sum_eq_residue_products P β (r := r) hq]
      exact congrArg (fun z : ℝ => L*z) (beta_covariance_identity P β (r := r) hq)
end H1LowTail
end
end
/- H1CFourierSquare -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def smoothShortCovariance (M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ d₁ ∈ reducedModuli D a, ∑ d₂ ∈ reducedModuli D a,
    c d₁*c d₂*((M*dyadicCutoffMass/(d₁.lcm d₂ : ℝ))*betaCovariance P β d₁ d₂)
theorem smoothWMain_sub_smoothUMain_eq_covariance (M : ℝ) (P D : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (hD : ∀ d ∈ D, 0 < d) :
    smoothWMain M P D β c a - smoothUMain M P D β c a =
      smoothShortCovariance M P D β c a := by
  rw [smoothWMain_eq_compatible_sum]
  unfold smoothUMain smoothShortCovariance
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro d₁ hd₁
  apply sum_congr rfl
  intro d₂ hd₂
  have h₁ := hD d₁ (mem_filter.mp hd₁).1
  have h₂ := hD d₂ (mem_filter.mp hd₂).1
  rw [← weightedZeroMode_eq_covariance P β M h₁, mul_sum]
  simp only [mul_sum]
  let A := c d₁*c d₂
  let B := M*dyadicCutoffMass/(d₁.lcm d₂ : ℝ)
  let φ := ((d₁.gcd d₂).totient : ℝ)
  have hPrincipal : uModulusCoefficient P β c d₁ d₂ *
        ((M*dyadicCutoffMass)*((d₁*d₂).totient : ℝ)/(d₁*d₂ : ℕ)) =
      A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ) := calc
    _ = A*coprimeMass P β d₁*coprimeMass P β d₂*
        (((M*dyadicCutoffMass)*((d₁*d₂).totient : ℝ)/(d₁*d₂ : ℕ))/
          ((d₁.totient : ℝ)*(d₂.totient : ℝ))) := by
      unfold A uModulusCoefficient
      ring
    _ = _ := by
      rw [coprime_zero_density h₁ h₂ M]
      unfold B φ principalZeroMode
      ring
  have hMass : A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ) =
      ∑ n₁ ∈ P, ∑ n₂ ∈ P, A*B*
        ((if n₁.Coprime d₁ then β n₁ else 0)*(if n₂.Coprime d₂ then β n₂ else 0)/φ) := by
    unfold coprimeMass
    rw [sum_mul_sum]
    simp only [sum_div, mul_sum]
  rw [hPrincipal, hMass]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  rw [unitCenteredZeroMode_expand]
  unfold A B φ
  split_ifs <;> ring
private def lowTailSmoothSquare (M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m *
    (progressionRow P D β c a m - principalRow P D β c a m)^2
theorem lowTailSmoothSquare_eq_fourier_covariance {M : ℝ} (hM : 0 < M)
    (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (hD : ∀ d ∈ D, 0 < d) :
    let T := dyadicCutoffNatSupport M
    let w := fun m : ℕ => scaledDyadicCutoff M m
    let U₀ := smoothUMain M P D β c a
    lowTailSmoothSquare M P D β c a =
      smoothWNonzeroMode M P D β c a + smoothShortCovariance M P D β c a +
        (dispersionU T P D w β c a - U₀) - 2*(dispersionV T P D w β c a - U₀) := by
  dsimp only
  rw [lowTailSmoothSquare, dispersion_identity,
    dispersionW_eq_smoothWMain_add_nonzeroMode hM P D β c a (fun d hd => (hD d hd).ne'),
    ← smoothWMain_sub_smoothUMain_eq_covariance M P D β c a hD]
  ring
theorem lowTailSignedError_sq_le_commonSmoothSquare (M : ℝ)
    (V T P U : Finset ℕ) (ρ α β f : ℕ → ℝ) (a : ℤ)
    (hT : T ⊆ dyadicCutoffNatSupport M)
    (hW : ∀ m ∈ dyadicCutoffNatSupport M, 0 ≤ scaledDyadicCutoff M m)
    (hmajor : ∀ m ∈ T, 1 ≤ scaledDyadicCutoff M m) :
    (∑ s ∈ V, ρ s * signedError T P (U.image (s*·)) α β (fun d => f (d/s)) a)^2 ≤
      ((∑ s ∈ V, (ρ s)^2)*(∑ m ∈ T, (α m)^2))*
        ∑ s ∈ V, lowTailSmoothSquare M P (U.image (s*·)) β (fun d => f (d/s)) a := by
  apply (sum_mul_sq_le_sq_mul_sq V ρ _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  have h := signedError_sq_le_smoothed_dispersion T (dyadicCutoffNatSupport M)
    P (U.image (s*·)) α β (fun d => f (d/s)) (fun m => scaledDyadicCutoff M m) a hT hW hmajor
  rw [← dispersion_identity] at h
  simpa only [lowTailSmoothSquare] using h
private theorem reducedModuli_common_eq_image (U : Finset ℕ) (s : ℕ) (a : ℤ)
    (h : ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    reducedModuli (U.image (s*·)) a = U.image (s*·) := by
  apply filter_eq_self.mpr
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  exact h j hj
theorem lowTailSmoothWNonzero_common_eq_physical (M : ℝ) (P U V : Finset ℕ)
    (β f : ℕ → ℝ) (a : ℤ) (hV : ∀ s ∈ V, 0 < s)
    (ha : ∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    (∑ s ∈ V, smoothWNonzeroMode M P (U.image (s*·)) β (fun d => f (d/s)) a) =
      (bfiCellSum P U V fun s i j n₁ n₂ =>
        if WCompatible (s*i) (s*j) n₁ n₂ then
          (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
            ∑' h : ℤ, wPoissonFrequency M a (s*i) (s*j) n₁ n₂ h
        else 0).re := by
  simp only [bfiCellSum, Complex.re_sum]
  apply sum_congr rfl
  intro s hs
  have hred := reducedModuli_common_eq_image U s a (ha s hs)
  have hinj : Function.Injective (s*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i : ℕ) : (s*i)/s = i := Nat.mul_div_cancel_left i (hV s hs)
  simp only [smoothWNonzeroMode, hred, sum_image hinj.injOn, hdiv]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  by_cases h : WCompatible (s*i) (s*j) n₁ n₂
  · simp only [if_pos h, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    <;> ring
  · simp only [if_neg h, Complex.zero_re]
theorem lowTailSmoothCovariance_common_eq_zero (M : ℝ) (P U V : Finset ℕ)
    (β f : ℕ → ℝ) (a : ℤ) (hV : ∀ s ∈ V, 0 < s) (hU : ∀ j ∈ U, 0 < j)
    (ha : ∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    (∑ s ∈ V, smoothShortCovariance M P (U.image (s*·)) β (fun d => f (d/s)) a) =
      ∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
        ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂ := by
  apply sum_congr rfl
  intro s hs
  have hred := reducedModuli_common_eq_image U s a (ha s hs)
  have hinj : Function.Injective (s*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i : ℕ) : (s*i)/s = i := Nat.mul_div_cancel_left i (hV s hs)
  simp only [smoothShortCovariance, hred, sum_image hinj.injOn, hdiv]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  rw [weightedZeroMode_eq_covariance P β M (r := s*j) (Nat.mul_pos (hV s hs) (hU i hi))]
theorem lowTailCommonSmoothSquare_le_fourier_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ (P U V : Finset ℕ) (β f : ℕ → ℝ) (a : ℤ),
      (∀ s ∈ V, 0 < s) → (∀ j ∈ U, 0 < j) →
      (∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) →
      (∑ s ∈ V, lowTailSmoothSquare M P (U.image (s*·)) β (fun d => f (d/s)) a) ≤
        (bfiCellSum P U V fun s i j n₁ n₂ =>
          if WCompatible (s*i) (s*j) n₁ n₂ then
            (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
              ∑' h : ℤ, wPoissonFrequency M a (s*i) (s*j) n₁ n₂ h
          else 0).re +
        (∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
          ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂) +
        C*(∑ s ∈ V, (smoothUErrorEnvelope P (U.image (s*·)) β (fun d => f (d/s)) a +
          2*smoothVErrorEnvelope P (U.image (s*·)) β (fun d => f (d/s)) a)) := by
  obtain ⟨CU,hCU,hUE⟩ := dispersionU_smooth_uniform_error
  obtain ⟨CV,hCV,hVE⟩ := dispersionV_smooth_uniform_error
  refine ⟨CU+CV, add_pos hCU hCV, ?_⟩
  intro M hM P U V β f a hV hU ha
  rw [← lowTailSmoothWNonzero_common_eq_physical M P U V β f a hV ha,
    ← lowTailSmoothCovariance_common_eq_zero M P U V β f a hV hU ha,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  let D := U.image (s*·)
  let c : ℕ → ℝ := fun d => f (d/s)
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    exact Nat.mul_pos (hV s hs) (hU j hj)
  let T := dyadicCutoffNatSupport M
  let w : ℕ → ℝ := fun m => scaledDyadicCutoff M m
  let u := dispersionU T P D w β c a - smoothUMain M P D β c a
  let v := dispersionV T P D w β c a - smoothUMain M P D β c a
  let eu := smoothUErrorEnvelope P D β c a
  let ev := smoothVErrorEnvelope P D β c a
  have hu : u ≤ CU*eu := (le_abs_self _).trans
    (hUE M hM T (scaledDyadicCutoff_mem_natSupport hM) P D β c a (fun d hd => (hD d hd).ne'))
  have hv : -v ≤ CV*ev := (neg_le_abs _).trans
    (hVE M hM T (scaledDyadicCutoff_mem_natSupport hM) P D β c a (fun d hd => (hD d hd).ne'))
  have hu' : CU*eu ≤ (CU+CV)*eu := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV.le)
    (smoothUErrorEnvelope_nonneg P D β c a)
  have hv' : CV*ev ≤ (CU+CV)*ev := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le)
    (smoothVErrorEnvelope_nonneg P D β c a)
  change lowTailSmoothSquare M P D β c a ≤
    smoothWNonzeroMode M P D β c a + smoothShortCovariance M P D β c a + (CU+CV)*(eu+2*ev)
  rw [lowTailSmoothSquare_eq_fourier_covariance hM P D β c a hD]
  change _ + _ + u - 2*v ≤ _ + _ + (CU+CV)*(eu+2*ev)
  rw [show (CU+CV)*(eu+2*ev) = (CU+CV)*eu+2*((CU+CV)*ev) by ring]
  linarith only [hu, hv, hu', hv']
end H1LowTail
end
end
/- H1CFourierSigned -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def lowTailPoissonBoxKernel (M : ℝ) (β f : ℕ → ℝ) : (ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :=
  fun q i j n₁ n₂ =>
    if WCompatible (q*i) (q*j) n₁ n₂ then
      (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
        ∑' h : ℤ, wPoissonFrequency M (-2) (q*i) (q*j) n₁ n₂ h
    else 0
end H1LowTail
end
end
/- H1CFourierResidual -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem window_price_for_original_moduli
    {X M v r s e : ℝ} (hX : 1 < X) (hM : M = X^(1-v))
    {q i j : ℕ} (hq : 0 < q) (hi : 0 < i) (hj : 0 < j)
    (hq' : (q : ℝ) ≤ 2*X^s) (hi' : (i : ℝ) ≤ X^r) (hj' : (j : ℝ) ≤ X^r) :
    let γ := Real.log ((i.gcd j : ℕ) : ℝ)/Real.log X
    let H := ⌊X^(v+2*(r-γ)+(s+γ)-1+e)⌋₊
    X^e/2 ≤ (M/((q*i).lcm (q*j) : ℝ))*((H : ℝ)+1) := by
  let g := i.gcd j
  let γ := Real.log (g : ℝ)/Real.log X
  let z := v+2*(r-γ)+(s+γ)-1
  let B := ((q*i).lcm (q*j) : ℝ)
  have hX' : 0 < X := zero_lt_one.trans hX
  have hM' : 0 < M := by rw [hM]; exact Real.rpow_pos_of_pos hX' _
  have hLog := Real.log_pos hX
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j hi
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hB : 0 < B := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (mul_ne_zero hq.ne' hi.ne') (mul_ne_zero hq.ne' hj.ne')))
  have hgX : (g : ℝ) = X^γ := by
    rw [Real.rpow_def_of_pos hX', show Real.log X*γ = Real.log (g : ℝ) by
      dsimp [γ]; field_simp [hLog.ne'], Real.exp_log hgR]
  have hBmul : (q*i).lcm (q*j)*g = q*i*j := calc
    _ = q*(i.gcd j*i.lcm j) := by rw [Nat.lcm_mul_left]; dsimp [g]; ring
    _ = _ := by rw [Nat.gcd_mul_lcm, mul_assoc]
  have hBRmul : B*(g : ℝ) = (q : ℝ)*i*j := by
    dsimp only [B]
    exact_mod_cast hBmul
  have hScale : 2*M*X^z*(g : ℝ) = (2*X^s)*X^r*X^r := calc
    _ = 2*(M*X^z*(g : ℝ)) := by ring
    _ = 2*X^((1-v)+z+γ) := by rw [hM, hgX, Real.rpow_add hX', Real.rpow_add hX']
    _ = 2*X^(s+r+r) := by rw [show (1-v)+z+γ = s+r+r by dsimp [z]; ring]
    _ = _ := by rw [Real.rpow_add hX', Real.rpow_add hX'] <;> ring
  have hsize : B ≤ 2*M*X^z := by
    have hmul : B*(g : ℝ) ≤ (2*M*X^z)*(g : ℝ) := by
      rw [hBRmul, hScale]
      exact mul_le_mul (mul_le_mul hq' hi' (Nat.cast_nonneg _) (by positivity)) hj'
        (Nat.cast_nonneg _) (by positivity)
    by_contra! h
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right h hgR)
  exact lowTailWindow_price hX' hM' hB hsize
theorem lowTailFourierResidual_sub_diagonal_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X M v r s e : ℝ), 1 < X → M = X^(1-v) →
      ∀ (P U V : Finset ℕ) (W₀ : ℝ), 0 ≤ W₀ → ∀ (β f : ℕ → ℝ),
      (∀ n ∈ P, |β n| ≤ W₀) →
      (∀ j ∈ U, 0 < j ∧ (j : ℝ) ≤ X^r ∧ |f j| ≤ 1) →
      (∀ q ∈ V, 0 < q ∧ (q : ℝ) ≤ 2*X^s) →
      let γ := fun g : ℕ => Real.log (g : ℝ)/Real.log X
      let H := fun g : ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+e)⌋₊
      let F := lowTailPoissonBoxKernel M β f
      let G := lowTailTruncatedOffDiagonal M (fun n => (β n : ℂ)) (fun j => (f j : ℂ)) H
      ‖bfiCellSum P U V (fun q i j n₁ n₂ => F q i j n₁ n₂-G q i j n₁ n₂) -
        bfiCellSum P U V (fun q i j n₁ n₂ => if n₁ = n₂ then F q i j n₁ n₂ else 0)‖ ≤
        (V.card : ℝ)*U.card^2*P.card^2*(W₀^2*(C/(1+X^e/2)^k)) := by
  obtain ⟨C,hC,hTail⟩ := wPoissonFrequency_truncation_firstOmitted k
  refine ⟨C,hC,?_⟩
  intro X M v r s e hX hM P U V W₀ hW₀ β f hβ hU hV
  let γ (g : ℕ) := Real.log (g : ℝ)/Real.log X
  let H (g : ℕ) := ⌊X^(v+2*(r-γ g)+(s+γ g)-1+e)⌋₊
  let F := lowTailPoissonBoxKernel M β f
  let G := lowTailTruncatedOffDiagonal M (fun n => (β n : ℂ)) (fun j => (f j : ℂ)) H
  have hX' : 0 < X := zero_lt_one.trans hX
  have hM' : 0 < M := by rw [hM]; exact Real.rpow_pos_of_pos hX' _
  have hβC (n : ℕ) (hn : n ∈ P) : ‖(β n : ℂ)‖ ≤ W₀ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hβ n hn
  have hfC (j : ℕ) (hj : j ∈ U) : ‖(f j : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hU j hj).2.2
  dsimp only
  rw [bfiCellSum_sub]
  apply bfiCellSum_norm
  intro q hq i hi j hj n₁ hn₁ n₂ hn₂
  change ‖F q i j n₁ n₂-G q i j n₁ n₂-(if n₁ = n₂ then F q i j n₁ n₂ else 0)‖ ≤ _
  by_cases hd : n₁ = n₂
  · subst n₂
    simp [G, lowTailTruncatedOffDiagonal] <;> positivity
  simp only [if_neg hd, sub_zero]
  by_cases hc : WCompatible (q*i) (q*j) n₁ n₂
  · have ht : n₁ ≠ n₂ ∧ WCompatible (q*i) (q*j) n₁ n₂ := ⟨hd,hc⟩
    simp only [F, G, lowTailPoissonBoxKernel, lowTailTruncatedOffDiagonal, if_pos hc, if_pos ht,
      ← mul_sub, norm_mul, Complex.norm_conj]
    have hW : ‖(β n₁ : ℂ)‖*‖(β n₂ : ℂ)‖*‖(f i : ℂ)‖*‖(f j : ℂ)‖ ≤ W₀^2 := by
      calc
        _ ≤ W₀*W₀*1*1 := mul_le_mul
          (mul_le_mul (mul_le_mul (hβC n₁ hn₁) (hβC n₂ hn₂) (norm_nonneg _) hW₀)
            (hfC i hi) (norm_nonneg _) (by positivity)) (hfC j hj) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    apply mul_le_mul hW _ (norm_nonneg _) (sq_nonneg _)
    have hPrice := window_price_for_original_moduli (e := e) hX hM (hV q hq).1 (hU i hi).1 (hU j hj).1
      (hV q hq).2 (hU i hi).2.1 (hU j hj).2.1
    change X^e/2 ≤ (M/((q*i).lcm (q*j) : ℝ))*((H (i.gcd j) : ℝ)+1) at hPrice
    apply (hTail M hM' (-2) (q*i) (q*j) n₁ n₂ (H (i.gcd j))
      (Nat.mul_pos (hV q hq).1 (hU i hi).1) (Nat.mul_pos (hV q hq).1 (hU j hj).1)).trans
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1 : ℝ)) hPrice) k)
  · have ht : ¬(n₁ ≠ n₂ ∧ WCompatible (q*i) (q*j) n₁ n₂) := fun h => hc h.2
    simp only [F, G, lowTailPoissonBoxKernel, lowTailTruncatedOffDiagonal,
      if_neg hc, if_neg ht, sub_zero, norm_zero]
    positivity
end H1LowTail
end
end
/- H1CFourierDiagonal -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem sum_divisor_indicator_le (A : Finset ℕ) {y : ℕ} (hy : y ≠ 0) :
    (∑ d ∈ A, if d ∣ y then (1 : ℝ) else 0) ≤ (y.divisors.card : ℝ) := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  exact card_le_card (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hy⟩)
theorem lowTailDiagonalDivisorCount (U V : Finset ℕ) (m n : ℕ) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U,
      if Int.ModEq (q*i : ℕ) ((m : ℤ)*n) (-2) ∧ Int.ModEq (q*j : ℕ) ((m : ℤ)*n) (-2)
      then (1 : ℝ) else 0) ≤ ((m*n+2).divisors.card : ℝ)^3 := by
  let y := m*n+2
  have hy : y ≠ 0 := by dsimp [y]; omega
  let I (d : ℕ) : ℝ := if d ∣ y then 1 else 0
  have hI (d : ℕ) : 0 ≤ I d := by dsimp [I]; split_ifs <;> norm_num
  calc
    _ ≤ ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, I q*I i*I j := by
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      split_ifs with h
      · have hi : q*i ∣ y := by
          dsimp [y]
          exact_mod_cast (show (q : ℤ)*i ∣ (m : ℤ)*n+2 from by
            simpa only [Nat.cast_mul, sub_neg_eq_add] using Int.modEq_iff_dvd.mp h.1.symm)
        have hj : q*j ∣ y := by
          dsimp [y]
          exact_mod_cast (show (q : ℤ)*j ∣ (m : ℤ)*n+2 from by
            simpa only [Nat.cast_mul, sub_neg_eq_add] using Int.modEq_iff_dvd.mp h.2.symm)
        simp only [I, if_pos ((dvd_mul_right q i).trans hi),
          if_pos ((dvd_mul_left i q).trans hi), if_pos ((dvd_mul_left j q).trans hj), mul_one, le_refl]
      · exact mul_nonneg (mul_nonneg (hI q) (hI i)) (hI j)
    _ = (∑ q ∈ V, I q)*(∑ i ∈ U, I i)*(∑ j ∈ U, I j) := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ (y.divisors.card : ℝ)*(y.divisors.card : ℝ)*(y.divisors.card : ℝ) := by
      exact mul_le_mul (mul_le_mul (sum_divisor_indicator_le V hy) (sum_divisor_indicator_le U hy)
        (sum_nonneg fun _ _ => hI _) (Nat.cast_nonneg _)) (sum_divisor_indicator_le U hy)
        (sum_nonneg fun _ _ => hI _) (by positivity)
    _ = _ := by dsimp [y]; ring
private def lowTailDiagonalProgression (M : ℝ) (q i j n : ℕ) : ℝ :=
  productProgressionWeight (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (-2) (q*i) (q*j) n n
private theorem lowTailDiagonalProgression_nonneg (M : ℝ) (q i j n : ℕ) :
    0 ≤ lowTailDiagonalProgression M q i j n := by
  unfold lowTailDiagonalProgression productProgressionWeight
  apply sum_nonneg
  intro m _
  split_ifs
  · exact scaledDyadicCutoff_nonneg M m
  · exact le_rfl
private theorem lowTailDiagonalProgression_sum (M K : ℝ) (U V : Finset ℕ) (n : ℕ)
    (hτ : ∀ m ∈ dyadicCutoffNatSupport M, ((m*n+2).divisors.card : ℝ)^3 ≤ K) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, lowTailDiagonalProgression M q i j n) ≤
      ((dyadicCutoffNatSupport M).card : ℝ)*K := by
  let T := dyadicCutoffNatSupport M
  let F (m q i j : ℕ) : ℝ :=
    if Int.ModEq (q*i : ℕ) ((m : ℤ)*n) (-2) ∧ Int.ModEq (q*j : ℕ) ((m : ℤ)*n) (-2)
    then scaledDyadicCutoff M m else 0
  calc
    _ = ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ m ∈ T, F m q i j := rfl
    _ = ∑ q ∈ V, ∑ i ∈ U, ∑ m ∈ T, ∑ j ∈ U, F m q i j :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ q ∈ V, ∑ m ∈ T, ∑ i ∈ U, ∑ j ∈ U, F m q i j :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ m ∈ T, ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, F m q i j := sum_comm
    _ ≤ ∑ _ ∈ T, K := by
      apply sum_le_sum
      intro m hm
      apply le_trans _ ((lowTailDiagonalDivisorCount U V m n).trans (hτ m hm))
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      unfold F
      split_ifs
      · exact scaledDyadicCutoff_le_one M m
      · exact le_rfl
    _ = _ := by simp only [sum_const,nsmul_eq_mul,T]
private theorem lowTailDiagonalLcm_sum (U V : Finset ℕ) (S : ℕ)
    (hU : U ⊆ Icc 1 S) (hV : ∀ q ∈ V, 0 < q) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, 1/((q*i).lcm (q*j) : ℝ)) ≤
      (∑ q ∈ V, 1/(q : ℝ))*(commonHarmonic S)^3 := by
  calc
    _ ≤ ∑ q ∈ V, (1/(q : ℝ))*(commonHarmonic S)^3 := by
      apply sum_le_sum
      intro q hq
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hV q hq).ne'
      have hWeight := common_gcd_pair_weight_le q S (hV q hq) (fun _ => 1) (fun _ => by norm_num)
      simp only [mul_one] at hWeight
      change _ ≤ (commonHarmonic S)^2 * commonHarmonic S at hWeight
      calc
        _ ≤ ∑ i ∈ U, ∑ j ∈ Icc 1 S, 1/((q*i).lcm (q*j) : ℝ) :=
          sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => by positivity)
        _ ≤ ∑ i ∈ Icc 1 S, ∑ j ∈ Icc 1 S, 1/((q*i).lcm (q*j) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
        _ = (1/(q : ℝ))*(∑ i ∈ Icc 1 S, ∑ j ∈ Icc 1 S, (q : ℝ)/((q*i).lcm (q*j) : ℝ)) := by
          simp only [mul_sum]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          rw [← mul_div_assoc, div_mul_cancel₀ _ hqR]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [pow_succ] using hWeight) (by positivity)
    _ = _ := by rw [sum_mul]
theorem lowTailPoissonDiagonal_re_le {M K : ℝ} (hM : 0 < M)
    (P U V : Finset ℕ) (S : ℕ) (hU : U ⊆ Icc 1 S) (hV : ∀ q ∈ V, 0 < q)
    (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (β f : ℕ → ℝ)
    (hβ : ∀ n ∈ P, |β n| ≤ W₀) (hf : ∀ j ∈ U, |f j| ≤ 1)
    (hτ : ∀ n ∈ P, ∀ m ∈ dyadicCutoffNatSupport M, ((m*n+2).divisors.card : ℝ)^3 ≤ K) :
    (bfiCellSum P U V (fun q i j n₁ n₂ =>
      if n₁ = n₂ then lowTailPoissonBoxKernel M β f q i j n₁ n₂ else 0)).re ≤
      W₀^2*((P.card : ℝ)*((dyadicCutoffNatSupport M).card : ℝ)*K +
        (P.card : ℝ)*(M*|dyadicCutoffMass|)*((∑ q ∈ V, 1/(q : ℝ))*(commonHarmonic S)^3)) := by
  let Z (q i j : ℕ) := (M*|dyadicCutoffMass|)/((q*i).lcm (q*j) : ℝ)
  let F := lowTailPoissonBoxKernel M β f
  have hterm (q : ℕ) (hq : q ∈ V) (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ U)
      (n : ℕ) (hn : n ∈ P) :
      (F q i j n n).re ≤ W₀^2*(lowTailDiagonalProgression M q i j n+Z q i j) := by
    have hpos : 0 ≤ lowTailDiagonalProgression M q i j n+Z q i j := by
      exact add_nonneg (lowTailDiagonalProgression_nonneg M q i j n) (by dsimp [Z]; positivity)
    by_cases hc : WCompatible (q*i) (q*j) n n
    · have hq₁ := (Nat.mul_pos (hV q hq) (mem_Icc.mp (hU hi)).1).ne'
      have hq₂ := (Nat.mul_pos (hV q hq) (mem_Icc.mp (hU hj)).1).ne'
      let L := ((q*i).lcm (q*j) : ℝ)
      let R := (∑' h : ℤ, wPoissonFrequency M (-2) (q*i) (q*j) n n h).re
      have hPoisson : lowTailDiagonalProgression M q i j n = (M/L)*dyadicCutoffMass+R :=
        productProgressionWeight_eq_main_add_fourier hM (-2) hq₁ hq₂ hc
      have hR : |R| ≤ lowTailDiagonalProgression M q i j n+Z q i j := by
        rw [show R = lowTailDiagonalProgression M q i j n-(M/L)*dyadicCutoffMass by linarith only [hPoisson]]
        apply (abs_sub _ _).trans_eq
        rw [abs_of_nonneg (lowTailDiagonalProgression_nonneg M q i j n), abs_mul,
          abs_of_nonneg (by dsimp [L]; positivity : 0 ≤ M/L)]
        dsimp [Z,L]
        ring
      have hW : |β n*β n*f i*f j| ≤ W₀^2 := by
        simp only [abs_mul]
        calc
          _ ≤ W₀*W₀*1*1 := mul_le_mul
            (mul_le_mul (mul_le_mul (hβ n hn) (hβ n hn) (abs_nonneg _) hW₀)
              (hf i hi) (abs_nonneg _) (by positivity)) (hf j hj) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      simp only [F,lowTailPoissonBoxKernel,if_pos hc,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      change (β n*β n*f i*f j)*R ≤ _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul hW hR (abs_nonneg _) (sq_nonneg _)
    · simp only [F,lowTailPoissonBoxKernel,if_neg hc,Complex.zero_re]
      exact mul_nonneg (sq_nonneg _) hpos
  have hcollapsed : (bfiCellSum P U V (fun q i j n₁ n₂ =>
      if n₁ = n₂ then F q i j n₁ n₂ else 0)).re =
      ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, (F q i j n n).re := by
    simp only [bfiCellSum,Complex.re_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro n hn
    rw [sum_eq_single_of_mem n hn]
    · simp only [if_true]
    · intro m _ hm
      simp only [if_neg (Ne.symm hm),Complex.zero_re]
  change (bfiCellSum P U V (fun q i j n₁ n₂ => if n₁ = n₂ then F q i j n₁ n₂ else 0)).re ≤ _
  rw [hcollapsed]
  apply le_trans (sum_le_sum fun q hq => sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun n hn => hterm q hq i hi j hj n hn)
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hrotate : (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U,
      ∑ n ∈ P, (lowTailDiagonalProgression M q i j n+Z q i j)) =
      ∑ n ∈ P, ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, (lowTailDiagonalProgression M q i j n+Z q i j) := by
    calc
      _ = ∑ q ∈ V, ∑ i ∈ U, ∑ n ∈ P, ∑ j ∈ U, (lowTailDiagonalProgression M q i j n+Z q i j) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q ∈ V, ∑ n ∈ P, ∑ i ∈ U, ∑ j ∈ U, (lowTailDiagonalProgression M q i j n+Z q i j) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [hrotate]
  calc
    _ ≤ ∑ _n ∈ P, (((dyadicCutoffNatSupport M).card : ℝ)*K +
        (M*|dyadicCutoffMass|)*((∑ q ∈ V, 1/(q : ℝ))*(commonHarmonic S)^3)) := by
      apply sum_le_sum
      intro n hn
      simp only [sum_add_distrib]
      apply add_le_add (lowTailDiagonalProgression_sum M K U V n (hτ n hn))
      have hZ : (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, Z q i j) =
          (M*|dyadicCutoffMass|)*(∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, 1/((q*i).lcm (q*j) : ℝ)) := by
        simp only [Z,mul_sum,mul_one_div]
      rw [hZ]
      exact mul_le_mul_of_nonneg_left (lowTailDiagonalLcm_sum U V S hU hV) (by positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
theorem lowTailFourierResidual_re_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X M v r s e : ℝ), 1 < X → M = X^(1-v) →
      ∀ (P U V : Finset ℕ) (K W₀ : ℝ), 0 ≤ W₀ → ∀ (β f : ℕ → ℝ),
      (∀ n ∈ P, |β n| ≤ W₀) →
      (∀ j ∈ U, 0 < j ∧ (j : ℝ) ≤ X^r ∧ |f j| ≤ 1) →
      (∀ q ∈ V, 0 < q ∧ (q : ℝ) ≤ 2*X^s) →
      (∀ n ∈ P, ∀ m ∈ dyadicCutoffNatSupport M, ((m*n+2).divisors.card : ℝ)^3 ≤ K) →
      let γ := fun g : ℕ => Real.log (g : ℝ)/Real.log X
      let H := fun g : ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+e)⌋₊
      let F := lowTailPoissonBoxKernel M β f
      let G := lowTailTruncatedOffDiagonal M (fun n => (β n : ℂ)) (fun j => (f j : ℂ)) H
      (bfiCellSum P U V (fun q i j n₁ n₂ => F q i j n₁ n₂-G q i j n₁ n₂)).re ≤
        W₀^2*((P.card : ℝ)*((dyadicCutoffNatSupport M).card : ℝ)*K +
          (P.card : ℝ)*(M*|dyadicCutoffMass|)*
            ((∑ q ∈ V, 1/(q : ℝ))*(commonHarmonic ⌊X^r⌋₊)^3)) +
        (V.card : ℝ)*U.card^2*P.card^2*(W₀^2*(C/(1+X^e/2)^k)) := by
  obtain ⟨C,hC,hTail⟩ := lowTailFourierResidual_sub_diagonal_le k
  refine ⟨C,hC,?_⟩
  intro X M v r s e hX hM P U V K W₀ hW₀ β f hβ hU hV hτ
  have hM' : 0 < M := by rw [hM]; exact Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hU' : U ⊆ Icc 1 ⌊X^r⌋₊ := fun j hj =>
    mem_Icc.mpr ⟨(hU j hj).1,Nat.le_floor (hU j hj).2.1⟩
  have hDiag := lowTailPoissonDiagonal_re_le hM' P U V _ hU' (fun q hq => (hV q hq).1)
    W₀ hW₀ β f hβ (fun j hj => (hU j hj).2.2) hτ
  have hTail' := (Complex.re_le_norm _).trans (hTail X M v r s e hX hM P U V W₀ hW₀ β f hβ hU hV)
  rw [Complex.sub_re] at hTail'
  dsimp only
  linarith only [hDiag,hTail']
end H1LowTail
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss {σ : ℝ} (hσ : 0 < σ) (A C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := by
  let n := A+C
  let d : ℝ := σ/((n : ℝ)+1)
  let K : ℝ := (1+d⁻¹)^n
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : (1 : ℝ) ≤ x^d := Real.one_le_rpow hx hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog : Real.log x ≤ x^d/d := (le_div_iff₀ hd).mpr (by linarith)
  have hL : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1+Real.log x ≤ (1+d⁻¹)*x^d := by
    simpa only [add_mul, one_mul, div_eq_mul_inv, mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg : d*(n : ℝ) ≤ σ := by
    change (σ/((n : ℝ)+1))*(n : ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon : (x^d)^n ≤ x^σ := by
    have he : (x^d)^n = x^(d*(n : ℝ)) := by
      rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow : (1+Real.log x)^n ≤ K*x^σ := by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n := pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n := by
      simp only [n, pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x := by
      have hp : x^(1-σ)*x^σ = x := by
        rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)), hp]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]
theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]
theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']
theorem fixed_log_power_subpower (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → (1+Real.log x)^B ≤ C*x^δ := by
  obtain ⟨C,hC,hbound⟩ := powerSaving_absorbs_logLoss hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpow : x^(1-δ)*(C*x^δ) = C*x := calc
    _ = C*(x^(1-δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, show 1-δ+δ = 1 by ring, Real.rpow_one]
  have hb : x^(1-δ)*(1+Real.log x)^B ≤ C*x := by
    simpa only [pow_zero, div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem fouvryTau_log_rpow_of_cap (k B : ℕ) {A ε K d : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
      (hcap : (n : ℝ) ≤ K*x^d),
      (fouvryTau k n : ℝ)^A*(1+Real.log x)^B ≤ C*x^ε := by
  let δ := ε/(d+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩ := fouvryTau_rpow_subpower k hA hδ
  obtain ⟨L,hL,hlog⟩ := fixed_log_power_subpower B hδ
  refine ⟨(C*K^δ)*L, by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hbound : (fouvryTau k n : ℝ)^A ≤ (C*K^δ)*x^(d*δ) := calc
    _ ≤ C*(n : ℝ)^δ := hτ n hn
    _ ≤ C*(K*x^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le, mul_assoc]
  have htotal : d*δ+δ = ε := calc
    _ = δ*(d+1) := by ring
    _ = ε := div_mul_cancel₀ _ (show d+1 ≠ 0 by linarith)
  have hln : 0 ≤ (1+Real.log x)^B := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _ ≤ ((C*K^δ)*x^(d*δ))*(L*x^δ) := mul_le_mul hbound (hlog hx) hln (by positivity)
    _ = ((C*K^δ)*L)*(x^(d*δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, htotal]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelResidual -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem real_card_le_of_pos_le (S : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ b) : (S.card : ℝ) ≤ b := by
  have hSub : S ⊆ Icc 1 ⌊b⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have hc : (S.card : ℝ) ≤ (⌊b⌋₊ : ℕ) := by
    exact_mod_cast (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
  exact hc.trans (Nat.floor_le hb)
private theorem commonHarmonic_floor_rpow_le {X r : ℝ} (hX : 1 < X) (hr : r ≤ 1) :
    commonHarmonic ⌊X^r⌋₊ ≤ 1 + Real.log X := by
  let S := ⌊X^r⌋₊
  have hs := MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass.harmonicSum_le_one_add_log S
  have hS : (S : ℝ) ≤ X := (Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans hX).le _)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le hr)
  change commonHarmonic S ≤ _
  have hlog : Real.log (S : ℝ) ≤ Real.log X := by
    by_cases hsz : S = 0
    · simp only [hsz, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hX.le
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsz)) hS
  exact (show commonHarmonic S ≤ 1 + Real.log (S : ℝ) from by
    simpa only [MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass.harmonicSum, commonHarmonic,
      one_div] using hs).trans (add_le_add (le_refl 1) hlog)
theorem fullLevelFourierResidual_re_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0, ∀ (X M v r s : ℝ), 1 < X → M = X^(1-v) → (0 ≤ v ∧ v ≤ 1/2) →
      0 ≤ s → r+s ≤ 5/9 → s ≤ v-2*(κ/100) →
      ∀ (P U V : Finset ℕ) (W₀ : ℝ), 0 ≤ W₀ → ∀ (β f : ℕ → ℝ),
      (∀ n ∈ P, 0 < n ∧ (n : ℝ) ≤ 2*X^v ∧ |β n| ≤ W₀) →
      (∀ j ∈ U, 0 < j ∧ (j : ℝ) ≤ X^r ∧ |f j| ≤ 1) →
      (∀ q ∈ V, X^s ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*X^s) →
      let γ := fun g : ℕ => Real.log (g : ℝ)/Real.log X
      let H := fun g : ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+κ/100)⌋₊
      let F := lowTailPoissonBoxKernel M β f
      let G := lowTailTruncatedOffDiagonal M (fun n => (β n : ℂ)) (fun j => (f j : ℂ)) H
      (bfiCellSum P U V (fun q i j n₁ n₂ => F q i j n₁ n₂-G q i j n₁ n₂)).re ≤
        B*W₀^2*X^(1+v-s-κ/100) := by
  let e := κ/100
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (4/e)
  have hk' : 4 ≤ e*(k : ℝ) := by
    linarith only [(div_le_iff₀ he).mp hk]
  obtain ⟨C, hC, hResidual⟩ := lowTailFourierResidual_re_le k
  obtain ⟨Cτ, hCτ, hTau⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 0 (A := 3) (ε := e)
    (K := 10) (d := 1) (by norm_num) he (by norm_num) zero_le_one
  obtain ⟨CL, hCL, hLog⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 3 (A := 1) (ε := e)
    (K := 1) (d := 0) (by norm_num) he (by norm_num) le_rfl
  let D := 10*Cτ+4*|dyadicCutoffMass| * CL
  let E := 8*C*2^k
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨D+E, add_pos hD hE, ?_⟩
  intro X M v r s hX hM hv hs hlevel hsep P U V W₀ hW₀ β f hP hU hV
  have hx : 0 < X := zero_lt_one.trans hX
  have hm : 1 ≤ M := by
    rw [hM]
    exact Real.one_le_rpow hX.le (by linarith only [hv.2])
  have hXM : X^v*M = X := by rw [hM, ← Real.rpow_add hx, show v+(1-v)=1 by ring, Real.rpow_one]
  have hXP : (P.card : ℝ) ≤ 2*X^v := real_card_le_of_pos_le P (by positivity)
    (fun n hn => ⟨(hP n hn).1, (hP n hn).2.1⟩)
  have hXU : (U.card : ℝ) ≤ X^r := real_card_le_of_pos_le U (by positivity)
    (fun j hj => ⟨(hU j hj).1, (hU j hj).2.1⟩)
  have hVpos (q : ℕ) (hq : q ∈ V) : 0 < q :=
    Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx s).trans_le (hV q hq).1)
  have hXV : (V.card : ℝ) ≤ 2*X^s := real_card_le_of_pos_le V (by positivity)
    (fun q hq => ⟨hVpos q hq, (hV q hq).2⟩)
  have hMT : ((dyadicCutoffNatSupport M).card : ℝ) ≤ 5*M := by
    simp only [dyadicCutoffNatSupport, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 3*M by positivity), hm]
  have hDiv (n : ℕ) (hn : n ∈ P) (m : ℕ) (hmem : m ∈ dyadicCutoffNatSupport M) :
      ((m*n+2).divisors.card : ℝ)^3 ≤ Cτ*X^e := by
    have hmn : ((m*n+2 : ℕ) : ℝ) ≤ 10*X := by
      have hmb : (m : ℝ) ≤ 4*M := by
        have hceil := (mem_Icc.mp hmem).2
        linarith only [(Nat.cast_le.mpr hceil : (m : ℝ) ≤ ⌈3*M⌉₊),
          Nat.ceil_lt_add_one (show 0 ≤ 3*M by positivity), hm]
      push_cast
      calc
        _ ≤ (4*M)*(2*X^v)+2 := add_le_add
          (mul_le_mul hmb (hP n hn).2.1 (Nat.cast_nonneg _) (by positivity)) (le_refl 2)
        _ = 8*(X^v*M)+2 := by ring
        _ = 8*X+2 := by rw [hXM]
        _ ≤ _ := by linarith only [hX]
    simpa only [fouvryTau_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, pow_zero, mul_one] using
      hTau hX.le (show 0 < m*n+2 by omega) (by simpa only [Real.rpow_one] using hmn)
  have hHarm : (commonHarmonic ⌊X^r⌋₊)^3 ≤ CL*X^e := by
    have hLogX : (1+Real.log X)^3 ≤ CL*X^e := by
      simpa only [fouvryTau_two, Nat.divisors_one, card_singleton, Nat.cast_one, Real.one_rpow, one_mul]
        using hLog hX.le Nat.one_pos (by simp)
    exact (pow_le_pow_left₀ (commonHarmonic_nonneg _)
      (commonHarmonic_floor_rpow_le hX (by linarith only [hlevel,hs])) _).trans hLogX
  have hInv : ∑ q ∈ V, 1/(q : ℝ) ≤ 2 := calc
    _ ≤ ∑ _q ∈ V, 1/X^s := sum_le_sum fun q hq =>
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx s) (hV q hq).1
    _ = (V.card : ℝ)/X^s := by simp only [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx s)).mpr hXV
  have hHarm₀ : 0 ≤ (commonHarmonic ⌊X^r⌋₊)^3 := pow_nonneg (commonHarmonic_nonneg _) _
  have hDiag : (P.card : ℝ)*((dyadicCutoffNatSupport M).card : ℝ)*(Cτ*X^e) +
      (P.card : ℝ)*(M*|dyadicCutoffMass|)*
        ((∑ q ∈ V, 1/(q : ℝ))*(commonHarmonic ⌊X^r⌋₊)^3) ≤ D*X^(1+e) := by
    calc
      _ ≤ (2*X^v)*(5*M)*(Cτ*X^e) +
          (2*X^v)*(M*|dyadicCutoffMass|)*(2*(CL*X^e)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul hXP hMT (Nat.cast_nonneg _) (by positivity)) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hXP (by positivity))
            (mul_le_mul hInv hHarm hHarm₀ (by norm_num))
            (mul_nonneg (sum_nonneg fun _ _ => by positivity) hHarm₀) (by positivity)
      _ = D*((X^v*M)*X^e) := by dsimp [D]; ring
      _ = _ := by rw [hXM, Real.rpow_add hx, Real.rpow_one]
  have hBoxes : (V.card : ℝ)*U.card^2*P.card^2 ≤ 8*X^(3 : ℝ) := by
    calc
      _ ≤ (2*X^s)*(X^r)^2*(2*X^v)^2 := by gcongr
      _ = 8*X^(s+r+r+v+v) := by rw [pow_two, pow_two]; simp only [Real.rpow_add hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith only [hlevel,hs,hv.2])) (by norm_num)
  have hDenom : X^(4 : ℝ) ≤ (1+X^e/2)^k*(2 : ℝ)^k := calc
    _ ≤ X^(e*(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX.le hk'
    _ = (X^e)^k := by rw [Real.rpow_mul hx.le, Real.rpow_natCast]
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hFreq : C/(1+X^e/2)^k ≤ (C*2^k)/X^(4 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hDenom hC.le).trans_eq (by ring)
  have hOmitted : (V.card : ℝ)*U.card^2*P.card^2*(W₀^2*(C/(1+X^e/2)^k)) ≤ E*W₀^2 := by
    calc
      _ ≤ (8*X^(3 : ℝ))*(W₀^2*((C*2^k)/X^(4 : ℝ))) := by gcongr
      _ ≤ (8*X^(4 : ℝ))*(W₀^2*((C*2^k)/X^(4 : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX.le (show (3 : ℝ) ≤ 4 by norm_num)) (by norm_num))
          (by positivity)
      _ = _ := by dsimp [E]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (4 : ℝ))] <;> ring
  have hBase : 1+e ≤ 1+v-s-e := by dsimp [e]; linarith only [hsep]
  have hOne : 1 ≤ X^(1+e) := Real.one_le_rpow hX.le (by linarith only [he])
  dsimp only
  apply (hResidual X M v r s e hX hM P U V (Cτ*X^e) W₀ hW₀ β f
    (fun n hn => (hP n hn).2.2) hU (fun q hq => ⟨hVpos q hq, (hV q hq).2⟩) hDiv).trans
  calc
    _ ≤ W₀^2*(D*X^(1+e)) + E*W₀^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hDiag (sq_nonneg _)) hOmitted
    _ ≤ W₀^2*(D*X^(1+e)) + (E*W₀^2)*X^(1+e) :=
      add_le_add (le_refl _) (le_mul_of_one_le_right (by positivity) hOne)
    _ = (D+E)*W₀^2*X^(1+e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX.le hBase) (by positivity)
private theorem coprimeMass_abs_le_card (P : Finset ℕ) (β : ℕ → ℝ) (d : ℕ)
    {W : ℝ} (hW : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) :
    |coprimeMass P β d| ≤ (P.card : ℝ)*W := by
  unfold coprimeMass
  calc
    _ ≤ ∑ n ∈ P, |if n.Coprime d then β n else 0| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le P (fun n => if n.Coprime d then β n else 0)
    _ ≤ ∑ _n ∈ P, W := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact hβ n hn
      · simpa only [abs_zero] using hW
    _ = _ := by simp only [sum_const, nsmul_eq_mul]
theorem principalEnvelope_le_card (P D : Finset ℕ) (β f : ℕ → ℝ) (a : ℤ)
    {W I K : ℝ} (hW : 0 ≤ W) (hI : 0 ≤ I) (hK : 0 ≤ K)
    (hβ : ∀ n ∈ P, |β n| ≤ W)
    (hD : ∀ d ∈ D, 0 < d ∧ |f d| ≤ 1 ∧ 1/(d.totient : ℝ) ≤ I ∧ (d.divisors.card : ℝ) ≤ K)
    (hτ : ∀ d ∈ D, ∀ j ∈ D, ((d*j).divisors.card : ℝ) ≤ K) :
    smoothUErrorEnvelope P D β f a + 2*smoothVErrorEnvelope P D β f a ≤
      (D.card : ℝ)^2*(3*((P.card : ℝ)*W)^2*I*K) := by
  let A := (P.card : ℝ)*W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hMass (d : ℕ) : |coprimeMass P β d| ≤ A := coprimeMass_abs_le_card P β d hW hβ
  have hMass' (d : ℕ) : coprimeMass P (fun n => |β n|) d ≤ A :=
    (le_abs_self _).trans (coprimeMass_abs_le_card P (fun n => |β n|) d hW
      (fun n hn => by simpa only [abs_abs] using hβ n hn))
  let D' := reducedModuli D a
  have hSub : D' ⊆ D := filter_subset _ _
  have hTerm (d : ℕ) (hd : d ∈ D') (j : ℕ) (hj : j ∈ D') :
      |uModulusCoefficient P β f d j| * ((d*j).divisors.card : ℝ) +
        2*(|vModulusCoefficient P β f d j| * coprimeMass P (fun n => |β n|) d *
          (j.divisors.card : ℝ)) ≤ 3*A^2*I*K := by
    obtain ⟨hdp,hfd,_,_⟩ := hD d (hSub hd)
    obtain ⟨hjp,hfj,hφj,hτj⟩ := hD j (hSub hj)
    have hφd : 1/(d.totient : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hdp)).mpr
      simpa only [one_mul] using (show (1 : ℝ) ≤ d.totient by
        exact_mod_cast Nat.totient_pos.mpr hdp)
    have hτdj := hτ d (hSub hd) j (hSub hj)
    have hPosMass : 0 ≤ coprimeMass P (fun n => |β n|) d := by
      unfold coprimeMass
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hInvAbs (u : ℕ) : |((u.totient : ℝ)⁻¹)| = (u.totient : ℝ)⁻¹ :=
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hu : |uModulusCoefficient P β f d j| ≤ I*A*A := calc
      _ = (|f d| * |f j| * (1/(d.totient : ℝ))*(1/(j.totient : ℝ)))*
          |coprimeMass P β d| * |coprimeMass P β j| := by
        simp only [uModulusCoefficient, div_eq_mul_inv, mul_inv, abs_mul, hInvAbs, one_mul] <;> ring
      _ ≤ (1*1*1*I)*A*A := by gcongr <;> first | assumption | exact hMass _
      _ = _ := by ring
    have hv : |vModulusCoefficient P β f d j| ≤ I*A := calc
      _ = (|f d| * |f j| * (1/(j.totient : ℝ))) * |coprimeMass P β j| := by
        simp only [vModulusCoefficient, div_eq_mul_inv, abs_mul, hInvAbs, one_mul]
      _ ≤ (1*1*I)*A := by gcongr <;> first | assumption | exact hMass _
      _ = _ := by ring
    calc
      _ ≤ (I*A*A)*K + 2*((I*A)*A*K) := by
        apply add_le_add (mul_le_mul hu hτdj (Nat.cast_nonneg _) (by positivity))
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul hv (hMass' d) hPosMass (by positivity))
          hτj (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  change smoothUErrorEnvelope P D β f a + 2*smoothVErrorEnvelope P D β f a ≤ _
  simp only [smoothUErrorEnvelope, smoothVErrorEnvelope, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _d ∈ D', ∑ _j ∈ D', 3*A^2*I*K :=
      sum_le_sum fun d hd => sum_le_sum fun j hj => hTerm d hd j hj
    _ = (D'.card : ℝ)^2*(3*A^2*I*K) := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hSub) 2) (by positivity)
theorem fullLevelPrincipalError_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ (X v r s : ℝ), 1 < X → r+s ≤ 5/9 → v+r+s ≤ 1-2*(κ/100) →
      ∀ (P U V : Finset ℕ) (W : ℝ), 0 ≤ W → ∀ (β f : ℕ → ℝ),
      (∀ n ∈ P, 0 < n ∧ (n : ℝ) ≤ 2*X^v ∧ |β n| ≤ W) →
      (∀ i ∈ U, X^r/2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ X^r ∧ |f i| ≤ 1) →
      (∀ q ∈ V, X^s ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*X^s) →
      (∑ q ∈ V, (smoothUErrorEnvelope P (U.image (q*·)) β (fun d => f (d/q)) (-2) +
        2*smoothVErrorEnvelope P (U.image (q*·)) β (fun d => f (d/q)) (-2))) ≤
        C*W^2*X^(1+v-s-κ/100) := by
  let e := κ/100
  let p := e/2
  have hp : 0 < p := by dsimp [e,p]; positivity
  obtain ⟨K,hK,hTau⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 0 (A := 1) (ε := p)
    (K := 4) (d := 2) (by norm_num) hp (by norm_num) (by norm_num)
  refine ⟨48*K^2,by positivity,?_⟩
  intro X v r s hX hLevel hWidth P U V W hW β f hP hU hV
  have hx : 0 < X := zero_lt_one.trans hX
  let I := 2*K*X^p/X^(r+s)
  let L := K*X^p
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hTau' (d : ℕ) (hd : 0 < d) (hcap : (d : ℝ) ≤ 4*X^2) :
      (d.divisors.card : ℝ) ≤ L := by
    simpa only [L,fouvryTau_two,Real.rpow_one,Real.rpow_two,pow_zero,mul_one] using
      hTau hX.le hd (by simpa only [Real.rpow_two] using hcap)
  have hBound {d : ℕ} (hd : (d : ℝ) ≤ 2*X^(r+s)) : (d : ℝ) ≤ 2*X := by
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX.le (show r+s ≤ 1 by linarith only [hLevel])
  have hPcard : (P.card : ℝ) ≤ 2*X^v := real_card_le_of_pos_le P (by positivity)
    (fun n hn => ⟨(hP n hn).1,(hP n hn).2.1⟩)
  have hUcard : (U.card : ℝ) ≤ X^r := real_card_le_of_pos_le U (by positivity)
    (fun i hi => ⟨Nat.cast_pos.mp ((by positivity : 0 < X^r/2).trans_le (hU i hi).1), (hU i hi).2.1⟩)
  have hVcard : (V.card : ℝ) ≤ 2*X^s := real_card_le_of_pos_le V (by positivity)
    (fun q hq => ⟨Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx s).trans_le (hV q hq).1), (hV q hq).2⟩)
  have hRow (q : ℕ) (hq : q ∈ V) :
      smoothUErrorEnvelope P (U.image (q*·)) β (fun d => f (d/q)) (-2) +
        2*smoothVErrorEnvelope P (U.image (q*·)) β (fun d => f (d/q)) (-2) ≤
        (X^r)^2*(3*((2*X^v)*W)^2*I*L) := by
    let D := U.image (q*·)
    have hqp : 0 < q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx s).trans_le (hV q hq).1)
    have hD (d : ℕ) (hd : d ∈ D) :
        0 < d ∧ X^(r+s)/2 ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2*X := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have hip := Nat.cast_pos.mp ((by positivity : 0 < X^r/2).trans_le (hU i hi).1)
      refine ⟨Nat.mul_pos hqp hip,?_,hBound ?_⟩
      · rw [Real.rpow_add hx,Nat.cast_mul]
        calc
          X^r*X^s/2 = X^s*(X^r/2) := by ring
          _ ≤ _ := mul_le_mul (hV q hq).1 (hU i hi).1 (by positivity) (Nat.cast_nonneg _)
      · rw [Real.rpow_add hx,Nat.cast_mul]
        calc
          _ ≤ (2*X^s)*X^r := mul_le_mul (hV q hq).2 (hU i hi).2.1 (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
    have hCard : (D.card : ℝ) ≤ X^r := (Nat.cast_le.mpr card_image_le).trans hUcard
    apply (principalEnvelope_le_card P D β (fun d => f (d/q)) (-2) hW hI hL
      (fun n hn => (hP n hn).2.2) ?_ ?_).trans
    · have hMass : (P.card : ℝ)*W ≤ (2*X^v)*W := mul_le_mul_of_nonneg_right hPcard hW
      gcongr
    · intro d hd
      obtain ⟨hdp,hdlo,hdhi⟩ := hD d hd
      have hτ : (d.divisors.card : ℝ) ≤ L := hTau' d hdp (hdhi.trans (by nlinarith [sq_nonneg (X-1)]))
      refine ⟨hdp,?_,?_,hτ⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        simpa only [Nat.mul_div_cancel_left i hqp] using (hU i hi).2.2
      · have hφ : (d : ℝ) ≤ (d.totient : ℝ)*(d.divisors.card : ℝ) := by
          exact_mod_cast (show d ≤ d.totient*d.divisors.card from by
            simpa only [fouvryTau_two] using le_totient_mul_fouvryTau_two d)
        calc
          _ ≤ (d.divisors.card : ℝ)/d :=
            (div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hdp) (by exact_mod_cast hdp)).mpr
              (by simpa only [one_mul,mul_one,mul_comm] using hφ)
          _ ≤ L/d := div_le_div_of_nonneg_right hτ (Nat.cast_nonneg _)
          _ ≤ L/(X^(r+s)/2) := div_le_div_of_nonneg_left hL (by positivity) hdlo
          _ = I := by dsimp [I,L]; ring
    · intro d hd j hj
      apply hTau' _ (Nat.mul_pos (hD d hd).1 (hD j hj).1)
      rw [Nat.cast_mul]
      exact (mul_le_mul (hD d hd).2.2 (hD j hj).2.2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ _q ∈ V, (X^r)^2*(3*((2*X^v)*W)^2*I*L) := sum_le_sum hRow
    _ = (V.card : ℝ)*((X^r)^2*(3*((2*X^v)*W)^2*I*L)) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (2*X^s)*((X^r)^2*(3*((2*X^v)*W)^2*I*L)) := mul_le_mul_of_nonneg_right hVcard (by positivity)
    _ = (48*K^2)*W^2*X^(2*v+r+e) := by
      dsimp [I,L]
      have hexp : 2*v+r+e = (v+v+r+r+s+p+p)-(r+s) := by dsimp [p]; ring
      rw [hexp,Real.rpow_sub hx]
      simp only [Real.rpow_add hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX.le
      (by dsimp [e]; linarith only [hWidth])) (by positivity)
end H1LowTail
end
end

open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate
open H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TailBalancedNonzero

private theorem rectangular_discrepancy (T B U V : Finset ℕ) (f g a β : ℕ→ℝ)
    (hV : ∀ q∈V,0<q) (hOdd : ∀ q∈V,∀ i∈U,Int.gcd (-2) (q*i:ℕ)=1) :
    let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
    (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n))) =
      ∑ q∈V,f q*signedError T B (U.image (q*·)) a β (fun d=>g (d/q)) (-2) := by
  classical
  intro D
  have hCong (m n d : ℕ) : Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) ↔ d∣m*n+2 := by
    constructor
    · intro h
      have h' : (d:ℤ)∣((m*n+2:ℕ):ℤ) := by
        simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
          dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
      exact_mod_cast h'
    · intro h
      have h' : (d:ℤ)∣((m*n+2:ℕ):ℤ) := by exact_mod_cast h
      apply Int.modEq_iff_dvd.mpr
      apply dvd_neg.mp
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
  have hD (d : ℕ) : (∑ m∈T,∑ n∈B,a m*β n*D d (m*n)) =
      bilinearDiscrepancy T B a β (-2) d := by
    have hAtom (m n : ℕ) : a m*β n*D d (m*n) =
        (if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then a m*β n else 0) -
          (if (m*n).Coprime d then a m*β n else 0)/(d.totient:ℝ) := by
      simp only [D,hCong,div_eq_mul_inv]
      split_ifs <;> ring
    unfold bilinearDiscrepancy
    simp_rw [hAtom,sum_sub_distrib,← sum_div]
  let F (mn qi : ℕ×ℕ) := a mn.1*β mn.2*(f qi.1*g qi.2*D (qi.1*qi.2) (mn.1*mn.2))
  calc
    _ = ∑ mn∈T×ˢB,∑ qi∈V×ˢU,F mn qi := by simp only [F,sum_product,mul_sum]
    _ = ∑ qi∈V×ˢU,∑ mn∈T×ˢB,F mn qi := sum_comm
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun q hq => ?_
      have hFilter : reducedModuli (U.image (q*·)) (-2) = U.image (q*·) :=
        filter_eq_self.mpr fun _ hd => by
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
          exact hOdd q hq i hi
      rw [signedError,hFilter,mul_sum,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (hV q hq) he)]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_div_cancel_left i (hV q hq),← hD]
      simp only [F,sum_product,mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring

private theorem cutoff_mass :
    dyadicCutoffMass =
      ((𝓕 (fun u:ℝ=>((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ))) (0:ℝ)).re := by
  have hb : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
      fun u => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ) := by
    funext u
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  simp only [dyadicCutoffMass,SchwartzMap.fourier_coe,hb]

end TailBalancedNonzero

end
end TailCoveredDispersionLibrary

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate ContDiff
namespace DiagnosticCoveredFull
open TailCoveredDispersionLibrary
open TailCoveredDispersionLibrary.H1LowTail TailCoveredDispersionLibrary.TwinH2.Linnik
open TailCoveredDispersionLibrary.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TailCoveredDispersionLibrary.TailBalancedNonzero



theorem covered_full_log :
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ t v r s:ℝ,1/3≤t→t≤v→v≤1/2→0≤r→0 ≤ s→(r≤(2-t)/3-ε-v+2*(ε/100))→
  (s≤v-2*(ε/100))→v+r+s≤1-2*(ε/100)→
  (v≤1-(2-t)/3-2*(ε/100)∨s≤t+193*ε/100)→
  ∀ (V U T B:Finset ℕ)(f g a β:ℕ→ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  (∀ i∈U,x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r∧i.Coprime 2)→
  (∀ i∈U,|g i|≤1)→
  let M:=x^(1-v);
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧|β n|≤w)→
  let γ(g:ℕ):ℝ:=log g/log x;
  let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+ε/100)⌋₊;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e;
  if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
  fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
  let J(i j:ℕ):ℤ:=(H (i.gcd j):ℤ);
  let m:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let Z:=∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β n*β k*z₀ (q*i) (q*j) n k;
  (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n)))^2≤
  ((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(C*w^2*x^(1+v-s)/(log x)^A+Z+(∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈B,∑ k∈B,if n≠k∧R (q*i) (q*j) n k then
  (β n:ℂ)*conj (β k:ℂ)*(g i:ℂ)*conj (g j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0).re) := by
  intro ε hε A
  let e := ε/100
  have he : 0<e := by unfold e; positivity
  obtain ⟨J₀,hJ₀,hSquare⟩ := lowTailCommonSmoothSquare_le_fourier_zero
  obtain ⟨B₀,hB₀,hTail⟩ := fullLevelFourierResidual_re_le hε
  obtain ⟨P₀,hP₀,hPrincipal⟩ := fullLevelPrincipalError_le hε
  have hLog := (isLittleO_log_rpow_rpow_atTop (A:ℝ) he).bound (show (0:ℝ)<1 by norm_num)
  refine ⟨B₀+J₀*P₀,by positivity,?_⟩
  filter_upwards [hLog,eventually_ge_atTop (16:ℝ)] with x hLog hx
  intro t v r s ht htv hv hr hs hInner hSep hTotal hWidth V U T B f g a β w hw hV hU hg M hT hB γ H R c hc b F J m z₀ D Z
  have hx₁ : 1<x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hM : 0<M := by dsimp [M]; positivity
  have hMod : r+s≤5/9 := by linarith only [ht,hInner,hSep,hε]
  have hv₀ : 0≤v := by linarith only [ht,htv]
  have hVs (q : ℕ) (hq : q∈V) : x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s := ⟨(hV q hq).1,(hV q hq).2.1⟩
  have hVpos (q : ℕ) (hq : q∈V) : 0<q := Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ s).trans_le (hVs q hq).1)
  have hUpos (i : ℕ) (hi : i ∈ U) : 0 < i :=
    Nat.cast_pos.mp ((div_pos (rpow_pos_of_pos hx₀ r) (by norm_num : (0 : ℝ) < 2)).trans_le (hU i hi).1)
  have hOdd (q : ℕ) (hq : q∈V) (i : ℕ) (hi : i∈U) : Int.gcd (-2) (q*i:ℕ)=1 := by
    change (2:ℕ).Coprime (q*i)
    exact Nat.coprime_mul_iff_right.mpr ⟨(hV q hq).2.2.symm,(hU i hi).2.2.symm⟩
  have hBn (n : ℕ) (hn : n∈B) : 0<n∧(n:ℝ)≤2*x^v∧|β n|≤w :=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ v).trans_le (hB n hn).1),(hB n hn).2.1,(hB n hn).2.2.2⟩
  have hUN (i : ℕ) (hi : i ∈ U) : 0 < i ∧ (i : ℝ) ≤ x^r ∧ |g i| ≤ 1 := ⟨hUpos i hi,(hU i hi).2.1,hg i hi⟩
  have hUR (i : ℕ) (hi : i∈U) : x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r∧|g i|≤1 := ⟨(hU i hi).1,(hU i hi).2.1,hg i hi⟩
  have hSu : T ⊆ dyadicCutoffNatSupport M := by
    intro m hm
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _,?_⟩
    exact Nat.cast_le.mp ((hT m hm).2.trans ((by linarith only [hM] : 2*M≤3*M).trans (Nat.le_ceil _)))
  have hMaj (m : ℕ) (hm : m∈T) : 1 ≤ scaledDyadicCutoff M m :=
    (scaledDyadicCutoff_eq_one hM (hT m hm)).ge
  have hCauchy := lowTailSignedError_sq_le_commonSmoothSquare M V T B U f a β g (-2)
    hSu (fun m _ => scaledDyadicCutoff_nonneg M m) hMaj
  have hSmooth := hSquare M hM B U V β g (-2) hVpos hUpos hOdd
  have hPrin := hPrincipal x v r s hx₁ hMod hTotal B U V w hw β g hBn hUR hVs
  let HH(d:ℕ):ℕ:=⌊x^(v+2*(r-γ d)+(s+γ d)-1+ε/100)⌋₊
  let FF := lowTailPoissonBoxKernel M β g
  let GG := lowTailTruncatedOffDiagonal M (fun n => (β n:ℂ)) (fun u => (g u:ℂ)) HH
  have hR := hTail x M v r s hx₁ rfl ⟨hv₀,hv⟩ hs hMod hSep B U V w hw β g hBn hUN hVs
  change (bfiCellSum B U V (fun q i j n k => FF q i j n k-GG q i j n k)).re≤ B₀*w^2*x^(1+v-s-e) at hR
  have hF : (bfiCellSum B U V FF).re ≤ B₀*w^2*x^(1+v-s-e)+(bfiCellSum B U V GG).re := by
    rw [← bfiCellSum_sub B U V FF GG, Complex.sub_re] at hR
    linarith only [hR]
  let Z' := ∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β n*β k*unitCenteredZeroMode M (q*i) (q*j) n k
  let E := ∑ q∈V,(smoothUErrorEnvelope B (U.image (q*·)) β (fun d => g (d/q)) (-2) +
    2*smoothVErrorEnvelope B (U.image (q*·)) β (fun d => g (d/q)) (-2))
  change _ ≤ (bfiCellSum B U V FF).re+Z'+J₀*E at hSmooth
  change E≤P₀*w^2*x^(1+v-s-e) at hPrin
  have hLog' : (log x)^A≤x^e := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx₁).le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _),one_mul] using hLog
  have hScale : (B₀+J₀*P₀)*w^2*x^(1+v-s-e)≤(B₀+J₀*P₀)*w^2*x^(1+v-s)/(log x)^A := by
    rw [rpow_sub hx₀,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (rpow_nonneg hx₀.le (1+v-s)) (pow_pos (log_pos hx₁) _) hLog')
      (by positivity)
  have hh₀ := hCauchy.trans (mul_le_mul_of_nonneg_left hSmooth (by positivity))
  have hFinal : (bfiCellSum B U V FF).re+Z'+J₀*E ≤
      (B₀+J₀*P₀)*w^2*x^(1+v-s)/(log x)^A+Z'+(bfiCellSum B U V GG).re := by
    calc
      _ ≤ (B₀*w^2*x^(1+v-s-e)+(bfiCellSum B U V GG).re)+Z'+J₀*(P₀*w^2*x^(1+v-s-e)) :=
        add_le_add (add_le_add hF (le_refl Z')) (mul_le_mul_of_nonneg_left hPrin hJ₀.le)
      _ = (B₀+J₀*P₀)*w^2*x^(1+v-s-e)+Z'+(bfiCellSum B U V GG).re := by ring
      _ ≤ _ := add_le_add (add_le_add hScale (le_refl _)) (le_refl _)
  have hh := hh₀.trans (mul_le_mul_of_nonneg_left hFinal (by positivity))
  rw [← TailBalancedNonzero.rectangular_discrepancy T B U V f g a β hVpos hOdd] at hh
  dsimp only [GG] at hh
  rw [TailBalancedFourier.printed_sum M B U V _ _ HH c hc hUpos hVpos] at hh
  simpa only [Z',unitCenteredZeroMode,centeredZeroMode,TailBalancedNonzero.cutoff_mass,
    HH,γ,TailBalancedFourier.cutoff_eq] using hh

end DiagnosticCoveredFull
end


/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := DiagnosticCoveredFull.covered_full_log
