import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/- Locally restored original HB estimates; archive and component license provenance are recorded in the source inventory. -/
namespace UpperNative204
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1LowTail
end H1LowTail
namespace H1Spectrum
end H1Spectrum
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
/-- The finite set of prime natural numbers at most `x`. -/
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
end AnalyticNumberTheory.Mertens
end

section
namespace AnalyticNumberTheory.Mertens
open Finset Real
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
/-- Truncate an arithmetic function to positive arguments at most `cutoff`. -/
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
end BombieriVinogradov.VaughanIdentity
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
end BombieriVinogradov.VaughanIdentity
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
/-- The real-valued Moebius head `G = mu_{<=v}`. -/
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end

section
namespace BombieriVinogradov
theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)
end BombieriVinogradov
end

section
namespace BombieriVinogradov
theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))
end BombieriVinogradov
end

section
namespace BombieriVinogradov
theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]
end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov
theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
end BombieriVinogradov
end

section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
/-- The real threshold used on the original Heath–Brown free factors. -/
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end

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

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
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
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
/-- The concrete strict-cutoff product for the original roughness condition. -/
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
theorem roughSiftingPrimeProduct_primeFactors (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
/-- Order j.val+1 of the actual order-six identity. The logarithm is the
last labelled factor, not a weight on the whole product. -/
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
end H1Tail.TypeIII
end
end

section
namespace BombieriVinogradov
theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- Finset.sum_mul_sum]
      ring
end BombieriVinogradov
end

section
namespace BombieriVinogradov
theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond
end BombieriVinogradov
end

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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
/-- The ordinary divisor count has an arbitrarily small positive-power
envelope. Only primes below the fixed cutoff contribute a constant. -/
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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
/-- The fixed-order ordered divisor function has a uniform subpower bound. -/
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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
/-- Any real positive power of a fixed ordered divisor function
is bounded by any prescribed positive power of its integer argument. -/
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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem fixed_log_power_subpower (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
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
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
/-- The same envelope for a single actual integer bounded by a fixed
power of the shell scale. This accommodates products without a coprimality
assumption between their integer factors. -/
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

section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem roughSiftingThreshold_le_prime_of_coprime {z : ℝ} {n p : ℕ}
    (hn : n.Coprime (roughSiftingPrimeProduct z)) (hp : p.Prime) (hd : p ∣ n) :
    z ≤ (p : ℝ) := by
  by_contra! h
  have hmem : p ∈ (roughSiftingPrimeProduct z).primeFactors := by
    rw [roughSiftingPrimeProduct_primeFactors]
    exact mem_filter.mpr
      ⟨AnalyticNumberTheory.Mertens.mem_primesUpTo.mpr ⟨hp, Nat.le_floor h.le⟩, h⟩
  have hg := Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
  rw [show n.gcd (roughSiftingPrimeProduct z) = 1 from hn] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
private theorem roughWeight_prod_cast_rpow (P : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
    (∏ p ∈ P, ((f p : ℕ) : ℝ)^a) = ((∏ p ∈ P, f p : ℕ) : ℝ)^a := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem roughOrdered_divisors_le_log_sq {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    {n : ℕ} (hn : n ≠ 0) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : ∀ p ∈ n.primeFactors, roughSiftingThreshold x ≤ (p : ℝ)) :
    (n.divisors.card : ℝ) ≤ (Real.log x)^2 := by
  let a := Real.log (Real.log x) / Real.log x
  have hx₀ : 0 < x := by linarith
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans hlog
  have hll₀ : 0 < Real.log (Real.log x) := Real.log_pos hlog
  have ha : 0 ≤ a := div_nonneg hll₀.le hlog₀.le
  have hz : (roughSiftingThreshold x)^a = Real.exp 1 := by
    rw [roughSiftingThreshold, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow : x^a = Real.log x := by
    have heq : Real.log x * a = Real.log (Real.log x) := by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀, heq, Real.exp_log hlog₀]
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ)+1 ≤ ((p^n.factorization p : ℕ) : ℝ)^a := by
    have hp₂ : (2 : ℝ) ≤ (p : ℝ)^a := calc
      _ ≤ Real.exp 1 := by simpa only [add_comm, one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      _ ≤ _ := hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m := n.factorization p
    change (m : ℝ)+1 ≤ ((p^m : ℕ) : ℝ)^a
    have htwo (k : ℕ) : (k : ℝ)+1 ≤ (2 : ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (2 : ℝ)^m := htwo m
      _ ≤ ((p : ℝ)^a)^m := pow_le_pow_left₀ (by norm_num) hp₂ m
      _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ)+1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ) : ℝ)^a :=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _ = (n : ℝ)^a := by rw [roughWeight_prod_cast_rpow, hprod]
    _ ≤ (x*x)^a :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _ = _ := by rw [Real.mul_rpow hx₀.le hx₀.le, hxpow, pow_two]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBArithmeticProduct_norm_le
    (fs : List (ArithmeticFunction ℝ)) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (hfs : ∀ f ∈ fs, ∀ d : ℕ, d ∣ m → ‖f d‖ ≤ L) :
    ‖fs.prod m‖ ≤ (L * (m.divisors.card : ℝ))^fs.length := by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
        rw [← Nat.map_div_right_divisors, card_map]
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ m.divisorsAntidiagonal, L * (L * (m.divisors.card : ℝ))^fs.length := by
          apply sum_le_sum
          intro v hv
          have hleft := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr : 0 < v.2 := Nat.pos_of_dvd_of_pos hright hm
          have hsub : v.2.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow : (L * (v.2.divisors.card : ℝ))^fs.length ≤
              (L * (m.divisors.card : ℝ))^fs.length :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound := ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hcard, List.length_cons, pow_succ]
          ring
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBOrderedFunction_norm_le (y : ℕ) (j : Fin 6)
    {f : ArithmeticFunction ℝ} (hf : f ∈ hardHBOrderedFunctions y j)
    {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X) :
    ‖f d‖ ≤ 1 + Real.log X := by
  have hL : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  simp only [hardHBOrderedFunctions, List.mem_append, List.mem_replicate,
    List.mem_singleton, or_assoc] at hf
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead, truncateLE_apply]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one, norm_one] using hL
  · rw [ArithmeticFunction.log_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
end H1Tail.TypeIII
end
end

section
namespace BombieriVinogradov
theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q
end BombieriVinogradov
end

section
namespace BombieriVinogradov
theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring
end BombieriVinogradov
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBBoxFactor (P : ℕ) (F : ArithmeticFunction ℝ) (B : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ B ∧ n.Coprime P then F n else 0, by
    split_ifs <;> simp⟩
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
/-- The labels choose the two groups, while the coefficient on each group
is the Dirichlet convolution of its restricted factors. -/
def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
    ArithmeticFunction ℝ := (((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private theorem mem_hardHBBoxFunctions (P : ℕ) (F : ArithmeticFunction ℝ)
    (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ))
    (hF : F ∈ hardHBBoxFunctions P fs boxes) :
    ∃ f ∈ fs, ∃ B ∈ boxes, F = hardHBBoxFactor P f B := by
  change F ∈ fs.zipWith (hardHBBoxFactor P) boxes at hF
  induction fs generalizing boxes with
  | nil => simp at hF
  | cons f fs ih =>
    cases boxes with
    | nil => simp at hF
    | cons B boxes =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact ⟨f,List.mem_cons_self,B,List.mem_cons_self,rfl⟩
      · obtain ⟨g,hg,C,hC,hFC⟩ := ih boxes hF
        exact ⟨g,List.mem_cons_of_mem _ hg,C,List.mem_cons_of_mem _ hC,hFC⟩
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private theorem mem_hardHBBoxAxisFactor {fs : List (ArithmeticFunction ℝ)} {labels : List Bool}
    {b : Bool} {F : ArithmeticFunction ℝ}
    (hF : F ∈ ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst) : F ∈ fs := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
  exact (List.of_mem_zip (List.mem_of_mem_filter hp)).1
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
theorem hardHBBoxAxis_norm_le {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) :
    ‖hardHBBoxAxis (hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        (hardHBOrderedFunctions y j) boxes) labels b n‖ ≤
      ((1+Real.log (2*x))*(Real.log x)^2)^12 := by
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions y j
  let gs := hardHBBoxFunctions P fs boxes
  let axis := ((gs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
  let L := 1+Real.log (2*x)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  have hdiv : (n.divisors.card : ℝ) ≤ (Real.log x)^2 :=
    roughOrdered_divisors_le_log_sq hx hlog hn.ne' hnx (fun p hp =>
      roughSiftingThreshold_le_prime_of_coprime hrough (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
  have hlen : axis.length ≤ 12 := by
    have hs : axis.length ≤ gs.length := by
      dsimp only [axis]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)
    have ht : gs.length ≤ fs.length := by
      simp only [gs,hardHBBoxFunctions,List.length_zipWith]
      exact min_le_left _ _
    exact hs.trans (ht.trans (by
      dsimp only [fs]
      rw [hardHBOrderedFunctions_length]
      have hj := j.isLt
      omega))
  have hf (F : ArithmeticFunction ℝ) (hF : F ∈ axis) (d : ℕ) (hd : d ∣ n) : ‖F d‖ ≤ L := by
    obtain ⟨f,hf,B,_,rfl⟩ := mem_hardHBBoxFunctions P F fs boxes (mem_hardHBBoxAxisFactor hF)
    have hd₀ := Nat.pos_of_dvd_of_pos hd hn
    have hdX : (d : ℝ) ≤ 2*x := (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    change ‖if d ∈ B ∧ d.Coprime P then f d else 0‖ ≤ L
    split_ifs
    · exact hardHBOrderedFunction_norm_le y j hf (by linarith) hd₀ hdX
    · simpa only [norm_zero] using (zero_le_one.trans hL)
  change ‖axis.prod n‖ ≤ (L*(Real.log x)^2)^12
  calc
    _ ≤ (L*(n.divisors.card : ℝ))^axis.length :=
      hardHBArithmeticProduct_norm_le axis hn (zero_le_one.trans hL) hf
    _ ≤ (L*(Real.log x)^2)^axis.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv (zero_le_one.trans hL)) _
    _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL
      (one_le_pow₀ hlog.le)) hlen
end H1Tail.TypeIII
end
end

end UpperNative204
/-!
Bound the rough density error on the upper squarefree support.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1LowTail
end H1LowTail
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
theorem fouvryTau_two : ∀ (n : ℕ), fouvryTau 2 n = n.divisors.card := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_two
theorem fouvryTau_prime_pow : ∀ {p : ℕ} (hp : p.Prime) (k a : ℕ), fouvryTau k (p ^ a) = k.multichoose a := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.fouvryTau_prime_pow
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : ℕ) :
    ∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n ≤ 1 + Real.log (Q : ℝ) := by
  calc
    (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n) = (harmonic Q : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.Nat.DivisorHyperbolaPairs -/
section
namespace BombieriVinogradov
theorem divisorSigma_pair_inj : ∀ (Q : Nat), Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := @UpperNative204.BombieriVinogradov.divisorSigma_pair_inj
theorem divisorSigma_pair_mem_product : ∀ {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p), ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := @UpperNative204.BombieriVinogradov.divisorSigma_pair_mem_product
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.DivisorReciprocal -/
section
namespace BombieriVinogradov
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.DivisorHarmonicBound -/
section
namespace BombieriVinogradov
theorem sum_divisor_card_div_le_sum_one_div_sq : ∀ (Q : Nat), Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := @UpperNative204.BombieriVinogradov.sum_divisor_card_div_le_sum_one_div_sq
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.TotientDivisorBound -/
section
namespace BombieriVinogradov
theorem le_totient_mul_card_divisors : ∀ {n : Nat} (hn : 0 < n), n <= n.totient * n.divisors.card := @UpperNative204.BombieriVinogradov.le_totient_mul_card_divisors
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalTotient -/
section
namespace BombieriVinogradov
theorem one_div_totient_le_divisor_card_div : ∀ {n : Nat} (hn : 0 < n), 1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := @UpperNative204.BombieriVinogradov.one_div_totient_le_divisor_card_div
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum -/
section
namespace BombieriVinogradov
theorem sum_one_div_totient_le_sum_one_div_sq : ∀ (Q : Nat), Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := @UpperNative204.BombieriVinogradov.sum_one_div_totient_le_sum_one_div_sq
theorem sum_one_div_totient_le_one_add_log_sq : ∀ (Q : Nat), Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := @UpperNative204.BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq
end BombieriVinogradov
end
/- H2CommonGcdWeight -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
theorem commonHarmonic_nonneg (S : ℕ) : 0 ≤ commonHarmonic S := by
  exact sum_nonneg (fun _ _ => by positivity)
theorem sum_one_div_multiples_eq : ∀ (S h : ℕ) (hh : 0 < h), (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := @UpperNative204.TwinH2.Linnik.sum_one_div_multiples_eq
theorem sum_one_div_multiples_le : ∀ (S h : ℕ) (hh : 0 < h), (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := @UpperNative204.TwinH2.Linnik.sum_one_div_multiples_le
end TwinH2.Linnik
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss : ∀ {σ : ℝ} (hσ : 0 < σ) (A C : ℕ), ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := @UpperNative204.H1Tail.TypeIII.powerSaving_absorbs_logLoss
end H1Tail.TypeIII
end
end
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
theorem fouvryTau_two_subpower : ∀ {δ : ℝ} (hδ : 0 < δ), ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := @UpperNative204.H1Tail.TypeIII.fouvryTau_two_subpower
theorem fouvryTau_subpower : ∀ (k : ℕ) {δ : ℝ} (hδ : 0 < δ), ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := @UpperNative204.H1Tail.TypeIII.fouvryTau_subpower
theorem fouvryTau_rpow_subpower : ∀ (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε), ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := @UpperNative204.H1Tail.TypeIII.fouvryTau_rpow_subpower
theorem fouvryTau_log_rpow_of_cap : ∀ (k B : ℕ) {A ε K d : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d), ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
      (hcap : (n : ℝ) ≤ K*x^d),
      (fouvryTau k n : ℝ)^A*(1+Real.log x)^B ≤ C*x^ε := @UpperNative204.H1Tail.TypeIII.fouvryTau_log_rpow_of_cap
end H1Tail.TypeIII
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrimeWeightAudit -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov BombieriVinogradov.PrimeCountingConversion
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
def hardHBPrimeDiscrepancy (w n : ℕ) : ℝ :=
  (if w ∣ n+2 then 1 else 0) - (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
theorem hardHBOrderedFunctions_length : ∀ (y : ℕ) (j : Fin 6), (hardHBOrderedFunctions y j).length = 2*(j.val+1) := @UpperNative204.H1Tail.TypeIII.hardHBOrderedFunctions_length
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeICoefficient -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBArithmeticProduct_norm_le : ∀ (fs : List (ArithmeticFunction ℝ)) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (hfs : ∀ f ∈ fs, ∀ d : ℕ, d ∣ m → ‖f d‖ ≤ L), ‖fs.prod m‖ ≤ (L * (m.divisors.card : ℝ))^fs.length := @UpperNative204.H1Tail.TypeIII.hardHBArithmeticProduct_norm_le
theorem hardHBOrderedFunction_norm_le : ∀ (y : ℕ) (j : Fin 6)
    {f : ArithmeticFunction ℝ} (hf : f ∈ hardHBOrderedFunctions y j)
    {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X), ‖f d‖ ≤ 1 + Real.log X := @UpperNative204.H1Tail.TypeIII.hardHBOrderedFunction_norm_le
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem roughSiftingThreshold_le_prime_of_coprime : ∀ {z : ℝ} {n p : ℕ}
    (hn : n.Coprime (roughSiftingPrimeProduct z)) (hp : p.Prime) (hd : p ∣ n), z ≤ (p : ℝ) := @UpperNative204.H1Tail.TypeIII.roughSiftingThreshold_le_prime_of_coprime
theorem roughOrdered_divisors_le_log_sq : ∀ {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    {n : ℕ} (hn : n ≠ 0) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : ∀ p ∈ n.primeFactors, roughSiftingThreshold x ≤ (p : ℝ)), (n.divisors.card : ℝ) ≤ (Real.log x)^2 := @UpperNative204.H1Tail.TypeIII.roughOrdered_divisors_le_log_sq
end H1Tail.TypeIII
end
end
/- H1BTypeIIOrderedBox -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBBoxFactor (P : ℕ) (F : ArithmeticFunction ℝ) (B : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ B ∧ n.Coprime P then F n else 0, by
    split_ifs <;> simp⟩
def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
    ArithmeticFunction ℝ := (((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
theorem hardHBBoxAxis_norm_le : ∀ {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))), ‖hardHBBoxAxis (hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        (hardHBOrderedFunctions y j) boxes) labels b n‖ ≤
      ((1+Real.log (2*x))*(Real.log x)^2)^12 := @UpperNative204.H1Tail.TypeIII.hardHBBoxAxis_norm_le
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
def fullLevelHBWeight (x : ℝ) : ℝ :=
  ((1+Real.log (2*x))*(Real.log x)^2)^12
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuOrderedSaving -/
section
noncomputable section
open Finset Filter H1Transfer H1LowTail
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
theorem fullLevelHBWeight_le_logPower {x : ℝ} (hx : 1 < x) (hlog : 1 ≤ Real.log x) :
    fullLevelHBWeight x ≤ (3 : ℝ)^12*(Real.log x)^36 := by
  have hTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hBase : 1+Real.log (2*x) ≤ 3*Real.log x := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hx).ne']
    linarith only [hTwo,hlog]
  have hBase₀ : 0 ≤ 1+Real.log (2*x) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx]))
  unfold fullLevelHBWeight
  calc
    _ ≤ ((3*Real.log x)*(Real.log x)^2)^12 :=
      pow_le_pow_left₀ (mul_nonneg hBase₀ (sq_nonneg _)) (mul_le_mul_of_nonneg_right hBase (sq_nonneg _)) _
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1WuRectangle -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def array (x : ℝ) (j : Fin 6) (b : List (Finset ℕ)) :=
  hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
    (hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j) b
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRough -/
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open scoped Classical Topology
namespace H1Tail
def ChenRough (Y : ℝ) (g : ArithmeticFunction ℝ) : Prop :=
  ∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCompanion -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
variable {X Q R U T z Y : ℝ} {m N q p r : ℕ} {B : Finset ℕ}
theorem chenPrimeFactors_card {r : ℕ} (hr : 0 < r) :
    r.primeFactors.card ≤ r.divisors.card := by
  exact card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,hr.ne'⟩)
theorem chenCommonPrime {r s : ℕ} (hr : 0 < r) (h : ¬r.Coprime s) :
    ∃ p ∈ r.primeFactors, p ∣ s := by
  have hn : r.gcd s ≠ 1 := h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hg.trans (Nat.gcd_dvd_left ..),hr.ne'⟩,
    hg.trans (Nat.gcd_dvd_right ..)⟩
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchOverlapScale -/
section
noncomputable section
open Finset Real H1AWu H1Transfer Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem eventually_chenRow_cap {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1+log (x^2) ≤ x^a ∧
      ∀ n : ℕ, (n:ℝ) ≤ x^2 → (n.divisors.card:ℝ) ≤ x^a := by
  obtain ⟨C,hC,hτ⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 0 (A := 1)
    (K := 1) (d := 2) (by norm_num) (half_pos ha) (by norm_num) (by norm_num)
  have hlog := (isLittleO_log_rpow_rpow_atTop (1:ℝ) ha).bound (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlog,(tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (half_pos ha)).eventually_ge_atTop C] with x hx hl h₂ h₁
  have hx₀ := zero_lt_one.trans_le hx
  constructor
  · rw [rpow_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg hx),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] at hl
    rw [log_pow]
    push_cast
    linarith only [hl,h₂]
  · intro n hn
    by_cases hz : n = 0
    · simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    have hn' : (n:ℝ) ≤ 1*x^(2:ℝ) := by rw [one_mul,rpow_two]; exact hn
    have h : (n.divisors.card:ℝ) ≤ C*x^(a/2) := by
      simpa only [fouvryTau_two,rpow_one,pow_zero,mul_one] using hτ hx (Nat.pos_of_ne_zero hz) hn'
    exact h.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ x^(a/2))).trans_eq
      (by rw [← rpow_add hx₀,add_halves]))
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCenter -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open BombieriVinogradov.LargeSieve
open scoped Classical
namespace H1Tail
def chenUnitAverage (r n : ℕ) : ℝ := (if n.Coprime r then 1 else 0)/(r.totient:ℝ)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchDensity -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenProper_rough {Y : ℝ} (hY : 0 < Y) {d r : ℕ} (hr : 0 < r)
    (hy : ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)) (hd : d ∣ r) (hne : d ≠ r) :
    (d:ℝ) ≤ (r:ℝ)/Y := by
  have hx : r/d ≠ 1 := by
    intro h
    exact hne (by simpa only [h,mul_one] using Nat.mul_div_cancel' hd)
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hx
  have hpr : p ∣ r := hdp.trans (Nat.div_dvd_of_dvd hd)
  have hle := (hy p (Nat.mem_primeFactors.mpr ⟨hp,hpr,hr.ne'⟩)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hr hd)
      (Nat.pos_of_dvd_of_pos hd hr)) hdp))
  apply (le_div_iff₀ hY).mpr
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_eq
    (by exact_mod_cast Nat.mul_div_cancel' hd)
theorem chenTotient_rough {Y : ℝ} (hY : 0 < Y) {r : ℕ} (hr : 0 < r)
    (hy : ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)) :
    (r:ℝ)-r.totient ≤ (r.divisors.card:ℝ)*(r/Y) := by
  have hid : (r:ℝ) = ∑ d ∈ r.divisors, (d.totient:ℝ) := by exact_mod_cast (Nat.sum_totient r).symm
  have hr' := Nat.mem_divisors.mpr (show r ∣ r ∧ r ≠ 0 from ⟨dvd_refl _,hr.ne'⟩)
  have hsum : (r:ℝ)-r.totient = ∑ d ∈ r.divisors.erase r, (d.totient:ℝ) := by
    rw [sub_eq_iff_eq_add,Finset.sum_erase_add _ _ hr']
    exact hid
  rw [hsum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset r r.divisors))) (by positivity : 0 ≤ (r:ℝ)/Y))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hne,hmem⟩ := mem_erase.mp hd
  exact (Nat.cast_le.mpr (Nat.totient_le d)).trans
    (chenProper_rough hY hr hy (Nat.dvd_of_mem_divisors hmem) hne)
theorem chenUnitAverage_rough {Y : ℝ} (hY : 0 < Y) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hy : ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)) :
    |chenUnitAverage r n-1/(r:ℝ)| ≤
      (r.divisors.card:ℝ)/Y*(1/(r.totient:ℝ))+
        ∑ p ∈ n.primeFactors, if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0 := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hφ : (0:ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  rw [chenUnitAverage]
  by_cases hc : n.Coprime r
  · rw [if_pos hc,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hφ
      (Nat.cast_le.mpr (Nat.totient_le r))))]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    calc
      _ = ((r:ℝ)-r.totient)/(r*r.totient:ℝ) := by field_simp
      _ ≤ ((r.divisors.card:ℝ)*(r/Y))/(r*r.totient:ℝ) :=
        div_le_div_of_nonneg_right (chenTotient_rough hY hr hy) (by positivity)
      _ = _ := by field_simp
  · obtain ⟨p,hp,hpr⟩ := chenCommonPrime hn hc
    have hp' := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpr,hr.ne'⟩
    rw [if_neg hc,zero_div,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 1/(r:ℝ))]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (single_le_sum (f := fun p : ℕ =>
      if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) (fun _ _ => by split_ifs <;> positivity) hp)
    rw [if_pos ⟨hy p hp',hpr⟩]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchDensitySum -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenPrimeAverage {Y : ℝ} (hY : 0 < Y) {X : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 X) {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ S, ∑ p ∈ n.primeFactors, if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) ≤
      (n.divisors.card:ℝ)*(commonHarmonic X/Y) := by
  have hX := commonHarmonic_nonneg X
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chenPrimeFactors_card hn))
    (by positivity : 0 ≤ commonHarmonic X/Y))
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  by_cases hpy : Y ≤ (p:ℝ)
  · have hp₀ := (Nat.prime_of_mem_primeFactors hp).pos
    simp only [hpy,true_and]
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
    exact (sum_one_div_multiples_le X p hp₀).trans (div_le_div_of_nonneg_left hX hY hpy)
  · simp only [hpy,false_and,if_false,sum_const_zero]
    positivity
theorem chenDensity_sum {Y T : ℝ} (hY : 0 < Y) (hT : 1 ≤ T) {X : ℕ}
    (hlog : 1+log X ≤ T) (hX : 1 ≤ X) (hτ : ∀ m ≤ X, (m.divisors.card:ℝ) ≤ T)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 X) {n : ℕ} (hn : 0 < n) (hnX : n ≤ X)
    {g : ArithmeticFunction ℝ} (hg : BoundedOne g) (hy : ChenRough Y g) :
    (∑ r ∈ S, |g r| * |chenUnitAverage r n-1/(r:ℝ)|) ≤ 2*T^3/Y := by
  have ht := zero_le_one.trans hT
  have hh : commonHarmonic X ≤ T :=
    (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log X).trans hlog
  have hφ : (∑ r ∈ S, 1/(r.totient:ℝ)) ≤ T^2 := by
    have h₀ : (1:ℝ) ≤ X := by exact_mod_cast hX
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    exact (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq X).trans
      (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg h₀)) hlog _)
  calc
    _ ≤ ∑ r ∈ S, (T/Y*(1/(r.totient:ℝ))+
        ∑ p ∈ n.primeFactors, if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr₀,hrx⟩ := mem_Icc.mp (hs hr)
      by_cases hgr : g r = 0
      · rw [hgr,abs_zero,zero_mul]
        exact add_nonneg (by positivity) (sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      refine (mul_le_of_le_one_left (abs_nonneg _) (hg r)).trans ?_
      refine (chenUnitAverage_rough hY hn hr₀ (hy r hgr)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hτ _ hrx) hY.le) (by positivity)) le_rfl
    _ ≤ T/Y*T^2+T*(T^2/Y) := by
      rw [sum_add_distrib,← mul_sum]
      have hhh : commonHarmonic X ≤ T^2 := hh.trans (by nlinarith only [hT])
      exact add_le_add (mul_le_mul_of_nonneg_left hφ (by positivity))
        ((chenPrimeAverage hY hs hn).trans (mul_le_mul (hτ _ hnX)
          (div_le_div_of_nonneg_right hhh hY.le) (div_nonneg (commonHarmonic_nonneg _) hY.le) ht))
    _ = _ := by ring
end H1Tail
end
end
/- H1WuEqualKernel -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def hit (q y : ℕ) : ℝ := if q ∣ y+2 then 1 else 0
def plain (q r n y : ℕ) : ℝ :=
  hit (q*r) y-(if n.Coprime r then 1/(r:ℝ) else 0)*hit q y
theorem hit_total (V : Finset ℕ) (y : ℕ) :
    (∑ q ∈ V, |hit q y|) ≤ ((y+2).divisors.card:ℝ) := by
  have h : V.filter (fun q => q ∣ y+2) ⊆ (y+2).divisors :=
    fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,by omega⟩
  have he (q : ℕ) : |hit q y| = if q ∣ y+2 then (1:ℝ) else 0 := by
    unfold hit
    split_ifs <;> simp
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card h)
theorem totient_cap (q r : ℕ) : (q*r).totient ≤ q.totient*r := by
  rw [Nat.totient_eq_card_coprime]
  have hsub : (range (q*r)).filter (fun m => (q*r).Coprime m) ⊆
      (range (q*r)).filter (fun m => q.Coprime m) := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm,(Nat.coprime_mul_iff_left.mp hc).1⟩
  refine (card_le_card hsub).trans ?_
  clear hsub
  induction r with
  | zero => simp
  | succ r ih =>
    have hu : range (q*r+q) = range (q*r) ∪ Ico (q*r) (q*r+q) := by
      ext m
      simp only [mem_range,mem_union,mem_Ico]
      omega
    rw [Nat.mul_succ,hu,filter_union,Nat.mul_succ]
    refine (card_union_le _ _).trans (Nat.add_le_add ih ?_)
    exact (Nat.filter_coprime_Ico_eq_totient q (q*r)).le
theorem unit_cap {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (y : ℕ) :
    |chenUnitAverage q y/(r:ℝ)-chenUnitAverage (q*r) y| ≤
      1/(q.totient:ℝ)*|chenUnitAverage r y-1/(r:ℝ)| := by
  have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hp' : (0:ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hu : (0:ℝ) < (q*r).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hq hr))
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  unfold chenUnitAverage
  by_cases hq' : y.Coprime q
  case neg =>
    have h : ¬y.Coprime (q*r) := fun h => hq' (Nat.coprime_mul_iff_right.mp h).1
    rw [if_neg hq',if_neg h,zero_div,zero_div,zero_div,sub_zero,abs_zero]
    positivity
  by_cases hc : y.Coprime r
  case neg =>
    have h : ¬y.Coprime (q*r) := fun h => hc (Nat.coprime_mul_iff_right.mp h).2
    rw [if_pos hq',if_neg h,if_neg hc,zero_div,zero_div,sub_zero,zero_sub,abs_neg,
      abs_of_pos (by positivity),abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  rw [if_pos hq',if_pos (Nat.coprime_mul_iff_right.mpr ⟨hq',hc⟩),if_pos hc,
    show 1/(q.totient:ℝ)/r = 1/((q.totient:ℝ)*r) by ring]
  have hl : (q.totient:ℝ)*r.totient ≤ (q*r).totient := by
    exact_mod_cast Nat.totient_super_multiplicative q r
  have hh : ((q*r).totient:ℝ) ≤ (q.totient:ℝ)*r := by exact_mod_cast totient_cap q r
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hu hh)),
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp' (Nat.cast_le.mpr (Nat.totient_le r))))]
  refine (sub_le_sub (one_div_le_one_div_of_le (mul_pos hp hp') hl) le_rfl).trans_eq ?_
  ring
theorem discrepancy_hit (q y : ℕ) : hardHBPrimeDiscrepancy q y = hit q y-chenUnitAverage q y := by
  unfold hardHBPrimeDiscrepancy hit chenUnitAverage
  split_ifs <;> simp only [zero_div,one_div]
theorem plain_error {q r n y : ℕ} (hq : 0 < q) (hr : 0 < r) (hn : n ∣ y) :
    |hardHBPrimeDiscrepancy (q*r) y-plain q r n y-hardHBPrimeDiscrepancy q y/(r:ℝ)| ≤
      (1/(q.totient:ℝ)+|hit q y|)*|chenUnitAverage r y-1/(r:ℝ)| := by
  have he : hardHBPrimeDiscrepancy (q*r) y-plain q r n y-hardHBPrimeDiscrepancy q y/(r:ℝ) =
      chenUnitAverage q y/(r:ℝ)-chenUnitAverage (q*r) y+
      hit q y*((if n.Coprime r then 1/(r:ℝ) else 0)-1/(r:ℝ)) := by
    rw [discrepancy_hit,discrepancy_hit,plain]
    ring
  rw [he,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (unit_cap hq hr y) ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hc : n.Coprime r
  · rw [if_pos hc,sub_self,abs_zero]; exact abs_nonneg _
  have hy : ¬y.Coprime r := fun h => hc (h.of_dvd_left hn)
  rw [if_neg hc,chenUnitAverage,if_neg hy,zero_div]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualDensity -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def densityError (V U : Finset ℕ) (w g : ℕ → ℝ) (n y : ℕ) : ℝ :=
  ∑ q ∈ V, ∑ r ∈ U, w q*g r*(hardHBPrimeDiscrepancy (q*r) y-plain q r n y-
    hardHBPrimeDiscrepancy q y/(r:ℝ))
theorem density_error_bound {Y T : ℝ} (hY : 0 < Y) (hT : 1 ≤ T) {X : ℕ}
    (hlog : 1+log X ≤ T) (hX : 1 ≤ X) (hτ : ∀ m ≤ X, (m.divisors.card:ℝ) ≤ T)
    {V U : Finset ℕ} (hV : V ⊆ Icc 1 X) (hU : U ⊆ Icc 1 X)
    {w g : ℕ → ℝ} (hw : ∀ q ∈ V, |w q| ≤ 1) (hg : ∀ r ∈ U, |g r| ≤ 1)
    (hy : ∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ))
    {n y : ℕ} (hn : n ∣ y) (hy₀ : 0 < y) (hyX : y+2 ≤ X) :
    |densityError V U w g n y| ≤ 4*T^5/Y := by
  have ht := zero_le_one.trans hT
  have hφ : (∑ q ∈ V, 1/(q.totient:ℝ)) ≤ T^2 := by
    have h₀ : (1:ℝ) ≤ X := by exact_mod_cast hX
    refine (sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => by positivity)).trans ?_
    exact (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq X).trans
      (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg h₀)) hlog _)
  have h₁ : (∑ q ∈ V, (1/(q.totient:ℝ)+|hit q y|)) ≤ 2*T^2 := by
    rw [sum_add_distrib]
    have hhit := (hit_total V y).trans (hτ _ hyX)
    nlinarith only [hhit,hφ,hT]
  have hz : 0 ∉ U := by
    intro h
    have := (mem_Icc.mp (hU h)).1
    omega
  let f : ArithmeticFunction ℝ := ⟨fun r => if r ∈ U then g r else 0, if_neg hz⟩
  have he (r : ℕ) (hr : r ∈ U) : f r = g r := if_pos hr
  have he' (r : ℕ) (hr : r ∉ U) : f r = 0 := if_neg hr
  have hf : BoundedOne f := by
    intro r
    by_cases hr : r ∈ U
    · exact (congrArg abs (he _ hr)).trans_le (hg _ hr)
    · rw [he' _ hr,abs_zero]; exact zero_le_one
  have hr : ChenRough Y f := by
    intro r hr
    have hm : r ∈ U := Classical.byContradiction fun h => hr (he' _ h)
    exact hy r (fun h => hr ((he _ hm).trans h))
  have h₂ := chenDensity_sum hY hT hlog hX hτ hU hy₀ (by omega) hf hr
  refine le_trans ?_ ((mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => by positivity))
    (by positivity)).trans_eq (by ring))
  rw [sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hq₀ := (mem_Icc.mp (hV hq)).1
  have hr₀ := (mem_Icc.mp (hU hr)).1
  rw [he _ hr,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (hw _ hq))
    (plain_error hq₀ hr₀ hn) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  ring
theorem eventually_density_error {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (V U : Finset ℕ) (w g : ℕ → ℝ),
    (∀ q ∈ V, 0 < q ∧ (q:ℝ) ≤ x) → (∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x) →
    (∀ q ∈ V, |w q| ≤ 1) → (∀ r ∈ U, |g r| ≤ 1) →
    (∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    ∀ (n y : ℕ), n ∣ y → 0 < y → (y:ℝ) ≤ 4*x →
    |densityError V U w g n y| ≤ 4/x^(η/2) := by
  filter_upwards [eventually_ge_atTop (6:ℝ),eventually_chenRow_cap
    (show 0 < η/10 by positivity)] with x hx hcap
  intro V U w g hV hU hw hg hy n y hn hy₀ hyX
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hX : 1 ≤ ⌊x^2⌋₊ := Nat.le_floor (by simpa using (one_le_pow₀ hx₁ : 1 ≤ x^2))
  have hX' : (1:ℝ) ≤ ⌊x^2⌋₊ := by exact_mod_cast hX
  have hlog := (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX')
    (Nat.floor_le (sq_nonneg x)))).trans hcap.1
  have hτ (m : ℕ) (hm : m ≤ ⌊x^2⌋₊) :=
    hcap.2 m ((Nat.cast_le.mpr hm).trans (Nat.floor_le (sq_nonneg x)))
  have ht : 1 ≤ x^(η/10) := one_le_rpow hx₁ (by positivity)
  have hsub {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d ∧ (d:ℝ) ≤ x) : S ⊆ Icc 1 ⌊x^2⌋₊ :=
    fun d hd => mem_Icc.mpr ⟨(hS _ hd).1,Nat.le_floor ((hS _ hd).2.trans (by nlinarith only [hx]))⟩
  have hy' : y+2 ≤ ⌊x^2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hyX,hx])
  refine (density_error_bound (rpow_pos_of_pos hx₀ η) ht hlog hX hτ (hsub hV) (hsub hU)
    hw hg hy hn hy₀ hy').trans_eq ?_
  rw [← rpow_natCast _ 5,← rpow_mul hx₀.le,show (η/10)*((5:ℕ):ℝ) = η/2 by push_cast; ring,
    show x^η = x^(η/2)*x^(η/2) by rw [← rpow_add hx₀,add_halves]]
  field_simp
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSplit -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def oddPart (V : Finset ℕ) := V.filter fun q => (2:ℕ).Coprime q
def remainder (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) : ℝ :=
  ∑ m ∈ T, ∑ n ∈ P, α m*β n*densityError V U w g n (m*n)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCost -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S : Finset ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    (hS : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ Z) : (S.card:ℝ) ≤ Z := by
  have hsub : S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs : S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
theorem eventually_remainder {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (ν : ℝ) (V U T P : Finset ℕ) (w g α β : ℕ → ℝ),
    (∀ q ∈ V, 0 < q ∧ (q:ℝ) ≤ x) → (∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x) →
    (∀ q ∈ V, |w q| ≤ 1) → (∀ r ∈ U, |g r| ≤ 1) →
    (∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ m ∈ T, 0 < m ∧ (m:ℝ) ≤ 2*x^(1-ν)) →
    (∀ n ∈ P, 0 < n ∧ (n:ℝ) ≤ 2*x^ν) →
    (∀ m ∈ T, |α m| ≤ fullLevelHBWeight x) →
    (∀ n ∈ P, |β n| ≤ fullLevelHBWeight x) →
    |remainder V U T P w g α β| ≤ 16*(3:ℝ)^24*x/(log x)^N := by
  have hLog := (isLittleO_log_rpow_rpow_atTop ((N+72:ℕ):ℝ) (half_pos hη)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_density_error hη,hLog,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x herr hpow hx hl
  intro ν V U T P w g α β hV hU hw hg hy hT hP hα hβ
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hlog : (log x)^(N+72) ≤ x^(η/2) := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl₀.le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _),one_mul] using hpow
  have hp : 2*x^(1-ν)*(2*x^ν) = 4*x := by
    rw [mul_mul_mul_comm,← rpow_add hx₀,sub_add_cancel,rpow_one]
    ring
  have hc := (mul_le_mul (card_scale (by positivity) hT) (card_scale (by positivity) hP)
    (Nat.cast_nonneg _) (by positivity)).trans_eq hp
  have hW := fullLevelHBWeight_le_logPower hx hl
  let W := 3^12*(log x)^36
  have hW₀ : 0 ≤ W := by unfold W; positivity
  calc
    _ ≤ ∑ _m ∈ T, ∑ _n ∈ P, W*W*(4/x^(η/2)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      have he := herr V U w g hV hU hw hg hy n (m*n) (dvd_mul_left _ _)
        (Nat.mul_pos (hT _ hm).1 (hP _ hn).1) (by
          rw [Nat.cast_mul]
          exact (mul_le_mul (hT _ hm).2 (hP _ hn).2 (Nat.cast_nonneg _) (by positivity)).trans_eq hp)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul ((hα _ hm).trans hW) ((hβ _ hn).trans hW)
        (abs_nonneg _) hW₀) he (abs_nonneg _) (by positivity)
    _ = (T.card:ℝ)*P.card*(W*W*(4/x^(η/2))) := by simp only [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ 4*x*(W*W*(4/x^(η/2))) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 4*x*(W*W*(4/(log x)^(N+72))) := by gcongr
    _ = _ := by unfold W; rw [pow_add]; field_simp; ring
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real H1Tail.TypeIII H1LowTail
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TailBalancedDensity

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem printed_prime_product (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter]
  tauto

private theorem copied_product (x : ℝ) :
    roughSiftingPrimeProduct (roughSiftingThreshold x) = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P := by
  rw [printed_prime_product]
  rfl

private theorem printed_short (x v : ℝ) : fullLevelShortSupport x v = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  J := by
  ext n
  simp only [fullLevelShortSupport,copied_product,mem_filter]

private theorem printed_head (u : ℕ) : BombieriVinogradov.VaughanIdentity.moebiusHead u =
    ⟨fun n => if n≤u then (μ : ArithmeticFunction ℝ) n else 0, by simp⟩ := by
  ext n
  simp only [BombieriVinogradov.VaughanIdentity.moebiusHead,
    BombieriVinogradov.VaughanIdentity.truncateLE_apply,ArithmeticFunction.coe_mk] <;> split_ifs <;> rfl

private theorem printed_factor (P : ℕ) : H1Tail.TypeIII.hardHBBoxFactor P =
    (fun (f : ArithmeticFunction ℝ) (B : Finset ℕ) =>
      ⟨fun n => if n∈B∧n.Coprime P then f n else 0, by split_ifs <;> simp⟩) := by
  funext f B
  ext n
  simp only [H1Tail.TypeIII.hardHBBoxFactor,ArithmeticFunction.coe_mk] <;> split_ifs <;> rfl

private theorem printed_array (x : ℝ) (o : Fin 6) (b : List (Finset ℕ)) : array x o b = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  W := by
  simp only [array,hardHBBoxFunctions,hardHBOrderedFunctions,copied_product,printed_head,printed_factor]

private theorem filtered_error (V U : Finset ℕ) (w g : ℕ → ℝ) (n k : ℕ) :
    densityError (oddPart V) (oddPart U) w g n k =
      ∑ q∈V,∑ r∈U,w q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then
        hardHBPrimeDiscrepancy (q*r) k - plain q r n k - hardHBPrimeDiscrepancy q k/(r:ℝ) else 0) := by
  unfold densityError oddPart
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  have hp (r : ℕ) : Int.gcd (-2) ((q*r:ℕ):ℤ)=1 ↔ (2:ℕ).Coprime q ∧ (2:ℕ).Coprime r :=
    Nat.coprime_mul_iff_right
  by_cases hq : (2:ℕ).Coprime q
  · rw [if_pos hq,sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : (2:ℕ).Coprime r
    · rw [if_pos hr,if_pos ((hp r).mpr ⟨hq,hr⟩)]
    · rw [if_neg hr,if_neg (fun h => hr ((hp r).mp h).2),mul_zero]
  · rw [if_neg hq]
    symm
    refine sum_eq_zero fun r _ => ?_
    rw [if_neg (fun h => hq ((hp r).mp h).1),mul_zero]



theorem checkedA3 :
  ∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) k-p q r n k-D q k/(r:ℝ) else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N := by
  intro η hη N
  refine ⟨16*3^24,by positivity,?_⟩
  filter_upwards [eventually_remainder hη N,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1] with x h hx hl
  dsimp only
  intro t v L ht ht' htv hL hLex hv h₀ h₁ V U w g hV hU hw hg hRough o b lab T hb hlen hT
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hν : 1/3≤v := by linarith only [ht,htv]
  have hv₀ : 0≤v := by linarith only [hν]
  let F := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let α := hardHBBoxAxis (array x o b) lab true
  let β := hardHBBoxAxis (array x o b) lab false
  have hm (m : ℕ) (hm : m∈T) :
      x^(1-v)≤(m:ℝ) ∧ (m:ℝ)≤2*x^(1-v) ∧ m.Coprime F := by
    refine ⟨(hT m hm).1,(hT m hm).2.1,?_⟩
    unfold F
    rw [copied_product]
    exact (hT m hm).2.2
  have hm' (m : ℕ) (hm₀ : m∈T) : 0 < m ∧ (m:ℝ)≤2*x^(1-v) :=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hm m hm₀).1),(hm m hm₀).2.1⟩
  have hpre (a : ℝ) (ha : a≤1) : x^a≤x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le ha
  have hα (m : ℕ) (hm₀ : m∈T) : |α m|≤fullLevelHBWeight x := by
    simpa only [α,array,fullLevelHBWeight,Real.norm_eq_abs] using
      hardHBBoxAxis_norm_le hx hl ⌊(2*x)^(1/6:ℝ)⌋₊ o b lab true (hm' m hm₀).1
      ((hm' m hm₀).2.trans (mul_le_mul_of_nonneg_left (hpre _ (by linarith only [hv₀])) (by norm_num)))
      (hm m hm₀).2.2
  have hβ (n : ℕ) (hn : n∈fullLevelShortSupport x v) : |β n|≤fullLevelHBWeight x := by
    obtain ⟨h₁,_,h₂,h₃⟩ := mem_filter.mp hn
    simpa only [β,array,fullLevelHBWeight,Real.norm_eq_abs] using
      hardHBBoxAxis_norm_le hx hl ⌊(2*x)^(1/6:ℝ)⌋₊ o b lab false (mem_Icc.mp h₁).1
      (h₂.trans (mul_le_mul_of_nonneg_left (hpre v (by linarith only [hv])) (by norm_num))) h₃
  let Q := oddPart V
  let R := oddPart U
  let P := (fullLevelShortSupport x v).filter Squarefree
  have hQ (q : ℕ) (hq : q∈Q) : 0<q ∧ (q:ℝ)≤x := by
    have h := hV q (mem_filter.mp hq).1
    exact ⟨h.1,h.2.trans (hpre _ (by linarith only [hv]))⟩
  have hR (r : ℕ) (hr : r∈R) : 0<r ∧ (r:ℝ)≤x := by
    have h := hU r (mem_filter.mp hr).1
    exact ⟨h.1,h.2.trans (hpre L (by linarith only [hLex,hν,ht]))⟩
  have hP (n : ℕ) (hn : n∈P) : 0<n ∧ (n:ℝ)≤2*x^v := by
    obtain ⟨hn,_,h₂,_⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact ⟨(mem_Icc.mp hn).1,h₂⟩
  have h := h v Q R T P w g α β hQ hR (fun q hq => hw q (mem_filter.mp hq).1)
    (fun r hr => hg r (mem_filter.mp hr).1) hRough hm' hP hα (fun n hn => hβ n (mem_filter.mp hn).1)
  simp only [remainder,Q,R,filtered_error] at h
  simpa only [P,α,β,printed_short,printed_array,hardHBBoxAxis,hardHBPrimeDiscrepancy,plain,hit,one_div] using h

end TailBalancedDensity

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

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := TailBalancedDensity.checkedA3
