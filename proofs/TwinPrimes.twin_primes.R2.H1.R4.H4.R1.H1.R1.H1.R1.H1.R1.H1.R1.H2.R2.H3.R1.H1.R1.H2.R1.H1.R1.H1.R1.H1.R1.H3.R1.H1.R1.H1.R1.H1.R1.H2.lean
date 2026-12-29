import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil

section
open Finset Real
namespace H1Head
private theorem succ_le_geometric_mul {b : ℝ} (hb : 1 < b) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * b^e := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hc0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hc1 : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb0, one_mul]
    exact hb
  have hsum : (∑ j ∈ range (e + 1), (b⁻¹)^j) ≤ (1 - b⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - b⁻¹) := by
        rw [le_div_iff₀ (sub_pos.mpr hc1), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hc0.le _)
      _ = _ := one_div _
  have hfirst : ((e : ℝ) + 1) * (b⁻¹)^e ≤ ∑ j ∈ range (e + 1), (b⁻¹)^j := by
    calc
      _ = ∑ _j ∈ range (e + 1), (b⁻¹)^e := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (((e : ℝ) + 1) * (b⁻¹)^e) * b^e := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst.trans hsum) (pow_nonneg hb0.le _)

theorem divisorCard_powerEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^η := by
  let b : ℝ := (2 : ℝ)^η
  have hb : 1 < b := one_lt_rpow (by norm_num) hη
  let P : ℕ := ⌈(2 : ℝ)^η⁻¹⌉₊
  let K : ℝ := (1-b⁻¹)⁻¹
  have hbinv : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hb), one_mul]
    exact hb
  have hK : 1 ≤ K := by
    unfold K
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hbinv), one_mul]
    exact sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hb).le)
  refine ⟨K^P, one_le_pow₀ hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_rpow hη.ne']
  have hlarge (p : ℕ) (hp : P ≤ p) : (2 : ℝ) ≤ (p : ℝ)^η := by
    have hp' : (2 : ℝ)^η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h := rpow_le_rpow (rpow_nonneg (by norm_num) _) hp' hη.le
    rwa [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hη.ne', rpow_one] at h
  have htwo (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      push_cast
      rw [pow_succ]
      linarith
  let κ (p : ℕ) : ℝ := if p < P then K else 1
  have hκ (p : ℕ) : 0 ≤ κ p := by
    by_cases hp : p < P <;> simp [κ, hp, zero_le_one.trans hK]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ κ p * ((p : ℝ)^η)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < P
    · rw [show κ p = K by simp [κ, hsmall]]
      apply (succ_le_geometric_mul hb (n.factorization p)).trans
      have hbp : b ≤ (p : ℝ)^η := rpow_le_rpow (by norm_num) hp2 hη.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hb).le hbp _) (zero_le_one.trans hK)
    · rw [show κ p = 1 by simp [κ, hsmall], one_mul]
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) (hlarge p (le_of_not_gt hsmall)) _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^η)^(n.factorization p)) = (n : ℝ)^η := by
    have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hnprodReal : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
      exact_mod_cast hnprod
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^n.factorization p)^η := by
        apply prod_congr rfl
        intro p _
        rw [← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm,
          rpow_natCast_mul (Nat.cast_nonneg p)]
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) η, hnprodReal]
  have hκprod : (∏ p ∈ n.primeFactors, κ p) ≤ K^P := by
    have hsub : (n.primeFactors.filter (· < P)) ⊆ range P := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hcard := card_le_card hsub
    unfold κ
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hK (by simpa using hcard)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, (κ p * ((p : ℝ)^η)^(n.factorization p)) := by
      exact prod_le_prod (fun p _ => by positivity) hfac
    _ = _ * (n : ℝ)^η := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκprod (rpow_nonneg (Nat.cast_nonneg n) _)

end H1Head
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Head.Pascadi
noncomputable section
/-- The additive phase on the integral representatives modulo q. -/
def zeroFrequencyPhase (q : ℕ) (m : ℤ) (j : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ZMod.stdAddChar ((m : ZMod q) * (j : ZMod q))

/-- Ramanujan sum with the actual standard additive character. -/
def ramanujan (q : ℕ) (m : ℤ) : ℂ :=
  ∑ j ∈ (range q).filter (fun j => j.Coprime q), zeroFrequencyPhase q m j

/-- Inversion and multiplication by a unit permute the summation set. -/
theorem ramanujan_eq_unit_sum {q : ℕ} [NeZero q] (m : ℤ) (v : (ZMod q)ˣ) :
    ramanujan q m =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (↑((v * u)⁻¹) : ZMod q)) := by
  classical
  let E : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.mulLeft v).trans (Equiv.inv _)
  have hE (u : (ZMod q)ˣ) : E u = (v * u)⁻¹ := rfl
  have hu (u : (ZMod q)ˣ) : ((u : ZMod q).val).Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  have hmain : (∑ u : (ZMod q)ˣ,
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q))) = ramanujan q m := by
    unfold ramanujan
    refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hu u⟩
    · intro u _ w _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro j hj
      have ha := (mem_filter.mp hj)
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime j q).mpr ha.2
      exact ⟨u, mem_univ _, by rw [hu, ZMod.val_cast_of_lt (mem_range.mp ha.1)]⟩
    · intro u _
      unfold zeroFrequencyPhase
      rw [dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
  apply hmain.symm.trans
  simpa only [hE] using
    (E.sum_comp (fun u => ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)))).symm

private theorem moebius_coprime_indicator {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) =
      (if j.Coprime q then 1 else 0) := by
  have hg : q.gcd j ≠ 0 := (Nat.gcd_pos_of_pos_left j hq).ne'
  have he : q.divisors.filter (fun d => d ∣ j) = (q.gcd j).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hg⟩, fun h => ⟨⟨h.1.1, hq.ne'⟩, h.1.2⟩⟩
  rw [← sum_filter, he]
  calc
    _ = ((μ : ArithmeticFunction ℂ) * ζ) (q.gcd j) := by
      rw [coe_mul_zeta_apply]
      simp only [intCoe_apply]
    _ = _ := by
      rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      by_cases h : j.Coprime q
      · have hg1 : q.gcd j = 1 := Nat.coprime_comm.mp h
        simp only [if_pos hg1, if_pos h]
      · have hg1 : q.gcd j ≠ 1 := fun g => h (Nat.coprime_comm.mp g)
        simp only [if_neg hg1, if_neg h]

private theorem sum_phase_multiples {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) (m : ℤ) :
    (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) =
      (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  obtain ⟨k, rfl⟩ := hdq
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hq
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have : NeZero (d * k) := ⟨hq.ne'⟩
  rw [Nat.mul_div_cancel_left _ hd, ← sum_filter]
  let z : ℂ := ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k)))
  have hpower (j : ℕ) : zeroFrequencyPhase (d*k) m (d*j) = z^j := by
    unfold zeroFrequencyPhase
    rw [dif_neg hq.ne']
    dsimp only [z]
    rw [← AddChar.map_nsmul_eq_pow]
    simp only [Nat.cast_mul, nsmul_eq_mul]
    congr 1
    ring
  have hsum : (∑ j ∈ range k, z^j) =
      ∑ j ∈ (range (d*k)).filter (fun j => d ∣ j), zeroFrequencyPhase (d*k) m j := by
    refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd),
        dvd_mul_right _ _⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro i hi
      obtain ⟨j,rfl⟩ := (mem_filter.mp hi).2
      exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp (mem_filter.mp hi).1)),rfl⟩
    · intro j _
      exact (hpower j).symm
  rw [← hsum]
  have hz_1 : z = 1 ↔ k ∣ m.natAbs := by
    change (ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k))) = 1) ↔ _
    rw [← (ZMod.stdAddChar (N := d*k)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ← Int.cast_natCast d, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
    have hnat : k ∣ m.natAbs ↔ (k : ℤ) ∣ m := by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (k : ℤ)) (b := m))
    rw [hnat]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t, mul_right_cancel₀ hdZ ?_⟩
      calc
        _ = ((d : ℤ) * (k : ℤ)) * t := ht
        _ = _ := by ring
    · rintro ⟨t,ht⟩
      exact ⟨t,by rw [ht]; ring⟩
  by_cases hk : k ∣ m.natAbs
  · simp [hk, hz_1.mpr hk]
  · rw [if_neg hk]
    have hp : z^k = 1 := by
      rw [← hpower, zeroFrequencyPhase, dif_neg hq.ne']
      simp
    have hgeom := geom_sum_mul z k
    rw [hp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (fun h => hk (hz_1.mp h)))

/-- Möbius expansion of the actual zero-frequency Ramanujan sum. -/
theorem ramanujan_divisor_formula {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramanujan q m =
      ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  classical
  unfold ramanujan
  rw [sum_filter]
  calc
    _ = ∑ j ∈ range q, (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) *
        zeroFrequencyPhase q m j := by
      apply sum_congr rfl
      intro j _
      rw [moebius_coprime_indicator hq]
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) *
        (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [sum_phase_multiples hq (Nat.dvd_of_mem_divisors hd)]

/-- This divisor majorant can be summed over dyadic moduli at the same
cost as the pointwise greatest-common-divisor majorant. -/
theorem ramanujan_norm_le_divisor_majorant {q : ℕ} (hq : 0 < q) {m : ℤ} (hm : m ≠ 0) :
    ‖ramanujan q m‖ ≤ ∑ r ∈ m.natAbs.divisors, if r ∣ q then (r : ℝ) else 0 := by
  rw [ramanujan_divisor_formula hq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ q.divisors, if q/d ∣ m.natAbs then ((q/d : ℕ) : ℝ) else 0 := by
      apply sum_le_sum
      intro d _
      by_cases h : q/d ∣ m.natAbs
      · simp only [if_pos h, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        have hmub : |((μ d : ℤ) : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast (abs_moebius_le_one (n := d))
        exact (mul_le_mul_of_nonneg_right hmub (Nat.cast_nonneg _)).trans_eq (one_mul _)
      · simp [h]
    _ = ∑ d ∈ q.divisors, if d ∣ m.natAbs then (d : ℝ) else 0 :=
      Nat.sum_div_divisors q (fun d => if d ∣ m.natAbs then (d : ℝ) else 0)
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, Int.natAbs_ne_zero.mpr hm⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, hq.ne'⟩, h.1.1⟩⟩

end
end H1Head.Pascadi
end

section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
abbrev TwoCuspModulus (r s : ℕ) := {c : ℕ // 0 < c ∧ s ∣ c ∧ r.Coprime c}

instance {r s : ℕ} (c : TwoCuspModulus r s) : NeZero c.val := ⟨c.property.1.ne'⟩

def twoCuspLevelUnit {r s : ℕ} (c : TwoCuspModulus r s) : (ZMod c.val)ˣ :=
  ZMod.unitOfCoprime r c.property.2.2

end
end H1.ShortC2
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Fixed inner and outer radii; there is no scale-dependent choice of bump. -/
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The real-valued fixed cutoff. -/
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x

theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff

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

/-- Dilation of the same fixed cutoff, not a newly chosen bump. -/
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)

theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)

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

/-- The complex-valued Schwartz function used with Mathlib's Fourier transform. -/
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)

@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl

/-- The dilation is also a genuine Schwartz function at every positive scale. -/
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))

private theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl

/-- Fourier normalization is Mathlib's `exp (-2 * π * I * x * w)`. -/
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

/-- A global rapid-decay bound, including frequency zero. -/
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

section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0

def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u

theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.ReciprocalWeil
theorem bezout_residue_inverse (c z : ℕ) (h : c.Coprime z) :
    (z : ZMod c)*(c.gcdB z : ZMod c) = 1 := by
  have he : (c : ℤ)*c.gcdA z + (z : ℤ)*c.gcdB z = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab c z).symm
  have hm := congrArg (fun n : ℤ => (n : ZMod c)) he
  simpa using hm

end TwinH2.ReciprocalWeil
end
end

section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
theorem sum_dvd_scaled_reciprocal_le
    (Q : Finset ℕ) {L U d : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U) :
    (∑ c ∈ Q, if d ∣ c then (d : ℝ)/(c : ℝ) else 0) ≤ (U : ℝ)/L := by
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_div, ite_self, sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [← sum_filter]
  let T := Q.filter (d ∣ ·)
  change (∑ c ∈ T, (d : ℝ)/(c : ℝ)) ≤ _
  have hcount : T.card ≤ U/d := by
    have hI : (Icc 1 (U/d)).card = U/d := by simp
    rw [← hI]
    refine card_le_card_of_injOn (fun c => c/d) ?_ ?_
    · intro c hc
      have htc : c ∈ T := hc
      have hmem := mem_filter.mp htc
      have hpos := hL.trans_le (mem_Icc.mp (hQ hmem.1)).1
      have hn : c/d ≠ 0 := by
        intro he
        have hz := Nat.div_mul_cancel hmem.2
        rw [he,zero_mul] at hz
        omega
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,
        Nat.div_le_div_right (mem_Icc.mp (hQ hmem.1)).2⟩
    · intro c hc c' hc' he
      have htc : c ∈ T := hc
      have htc' : c' ∈ T := hc'
      change c/d = c'/d at he
      exact (Nat.div_mul_cancel (mem_filter.mp htc).2).symm.trans
        ((congrArg (fun n : ℕ => n*d) he).trans (Nat.div_mul_cancel (mem_filter.mp htc').2))
  have hmass : (T.card : ℝ)*(d : ℝ) ≤ U := by
    exact_mod_cast (Nat.mul_le_mul_right d hcount).trans (Nat.div_mul_le_self U d)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _ ∈ T, (d : ℝ)/L := by
      apply sum_le_sum
      intro c hc
      have hLc := (mem_Icc.mp (hQ (mem_filter.mp hc).1)).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL' (by exact_mod_cast hLc)
    _ = (T.card : ℝ)*(d/L) := by simp
    _ = ((T.card : ℝ)*d)/L := by rw [mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hmass hL'.le

/-- The average of the norm of the actual Ramanujan sum over any sub-band.
Smooth support in [C/2, 5C/2] costs a factor at most five. -/
theorem sum_norm_ramanujan_div_le (Q : Finset ℕ) {L U : ℕ} (hL : 0 < L)
    (hQ : Q ⊆ Icc L U) {m : ℤ} (hm : m ≠ 0) :
    (∑ c ∈ Q, ‖ramanujan c m‖/(c : ℝ)) ≤ (U : ℝ)/L * m.natAbs.divisors.card := by
  calc
    _ ≤ ∑ c ∈ Q, ∑ d ∈ m.natAbs.divisors, if d ∣ c then (d : ℝ)/(c : ℝ) else 0 := by
      apply sum_le_sum
      intro c hc
      have hc' := hL.trans_le (mem_Icc.mp (hQ hc)).1
      apply (div_le_div_of_nonneg_right (ramanujan_norm_le_divisor_majorant hc' hm) (Nat.cast_nonneg _)).trans
      rw [div_eq_mul_inv, sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro d _
      by_cases h : d ∣ c <;> simp [h, div_eq_mul_inv]
    _ = ∑ d ∈ m.natAbs.divisors, ∑ c ∈ Q, if d ∣ c then (d : ℝ)/(c : ℝ) else 0 := by
      rw [sum_comm]
    _ ≤ ∑ _ ∈ m.natAbs.divisors, (U : ℝ)/L :=
      sum_le_sum fun _ _ => sum_dvd_scaled_reciprocal_le Q hL hQ
    _ = _ := by simp [mul_comm]

/-- The same average with an arbitrary complex smooth weight or mask. -/
theorem norm_weighted_ramanujan_div_le (Q : Finset ℕ) {L U : ℕ} (hL : 0 < L)
    (hQ : Q ⊆ Icc L U) {m : ℤ} (hm : m ≠ 0) (w : ℕ → ℂ)
    (hw : ∀ c ∈ Q, ‖w c‖ ≤ 1) :
    ‖∑ c ∈ Q, w c*ramanujan c m/(c : ℂ)‖ ≤ (U : ℝ)/L * m.natAbs.divisors.card := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_norm_ramanujan_div_le Q hL hQ hm)
  apply sum_le_sum
  intro c hc
  rw [norm_div, norm_mul, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)).trans_eq (one_mul _))
    (Nat.cast_nonneg _)

end
end H1Head.Pascadi
end

section
open Finset MeasureTheory Real Set H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
theorem twoCuspLevelUnit_inv_eq_level_inv {r s : ℕ} (c : TwoCuspModulus r s) :
    (↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val) = (r:ZMod c.val)⁻¹ :=
  (ZMod.inv_coe_unit (twoCuspLevelUnit c)).trans
    (congrArg Inv.inv (ZMod.coe_unitOfCoprime r c.property.2.2))

end
end H1.ShortC2
end

section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def twoCuspModuli (r s C : ℕ) : Finset (TwoCuspModulus r s) := by
  classical
  let t := (Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)
  let e (c : t) : TwoCuspModulus r s :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact t.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun c : TwoCuspModulus r s => c.val) h)⟩

@[simp] theorem mem_twoCuspModuli {r s C : ℕ} (c : TwoCuspModulus r s) :
    c ∈ twoCuspModuli r s C ↔ c.val ≤ C := by
  classical
  unfold twoCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg Subtype.val he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩

end
end H1.ShortC2
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- One explicit finite set containing every natural point of the cutoff support. -/
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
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

/-- The actual finite natural arithmetic progression equals the complete affine
integer lattice, even for negative representatives of the residue class. -/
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

/-- Canonical finite-support specialization of the arithmetic lattice bridge. -/
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Poisson summation on a real affine lattice, in the rescaled unit-period form. -/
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

/-- A telescoping majorant that remains bounded when the mesh tends to zero. -/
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

/-- The decay majorant with the main (zero-frequency) term removed. -/
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2

/-- Both halves of the nonzero integer lattice have mass at most one. -/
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

/-- The nonzero-frequency part of the rescaled Poisson series. -/
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)

/-- Uniform absolute control of the Fourier remainder. The same constant works
for every positive mesh and every real shift. -/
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

/-- Exact extraction of the zero frequency from the affine-lattice formula. -/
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

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4
def phase (c z : ℕ) (y b : ℤ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalPhase c (y*c.gcdB z) (b : ZMod c) else 0

end TwinH2.MaynardW4
end
end

section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h

theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Splitting off finitely many frequencies does not discard their phases. -/
theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, if_neg hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, if_pos hh]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
open Finset TwinH2.BFISection8
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
def bfiSection8WeightedRect (C D : Finset ℕ) (f : ℕ → ℕ → ℝ) (z : ℕ) (y : ℤ) : ℂ :=
  ∑ c ∈ C, ∑ d ∈ D, (f c d:ℂ)*TwinH2.MaynardW4.phase c z y d

end
end H1Transfer
end

section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4
theorem phase_eq_inverse (c z : ℕ) [NeZero c] (y b : ℤ)
    (hz : c.Coprime z) (hb : IsUnit (b : ZMod c)) :
    phase c z y b = ZMod.stdAddChar ((y : ZMod c)*((b : ZMod c)*z)⁻¹) := by
  have hi : ((b : ZMod c)*z)⁻¹=(c.gcdB z : ZMod c)*(b : ZMod c)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = ((z : ZMod c)*(c.gcdB z : ZMod c))*((b : ZMod c)*(b : ZMod c)⁻¹) := by ring
      _ = _ := by rw [bezout_residue_inverse c z hz,ZMod.mul_inv_of_unit _ hb,one_mul]
  simp only [phase,dif_neg (NeZero.ne c),if_pos hz,reciprocalPhase,if_pos hb,hi,Int.cast_mul,mul_assoc]

end TwinH2.MaynardW4
end
end

section
open Finset
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
/-- The actual `d` sum with the standard smooth dyadic majorant. The
summation over the units is a partition by the residue of `d` modulo `c`. -/
def fractionRowS1 (c : ℕ) [NeZero c] (D : ℝ) (r : (ZMod c)ˣ) (n : ℤ) : ℂ :=
  ∑ u : (ZMod c)ˣ,
    (∑ d ∈ dyadicCutoffNatSupport D, if Int.ModEq c (d : ℤ) ((u : ZMod c).val : ℤ)
      then (scaledDyadicCutoff D d : ℂ) else 0) *
        ZMod.stdAddChar ((n : ZMod c) * (↑((r*u)⁻¹) : ZMod c))

theorem fractionRowS1_eq_original {c : ℕ} [NeZero c] (D : ℝ) (r : (ZMod c)ˣ) (n : ℤ) :
    fractionRowS1 c D r n = ∑ d ∈ dyadicCutoffNatSupport D,
      if d.Coprime c then
        (scaledDyadicCutoff D d : ℂ) * ZMod.stdAddChar ((n : ZMod c)*((r : ZMod c)*(d : ZMod c))⁻¹)
      else 0 := by
  classical
  have hcond (d : ℕ) (u : (ZMod c)ˣ) : Int.ModEq c (d : ℤ) ((u : ZMod c).val : ℤ) ↔
      (d : ZMod c) = (u : ZMod c) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold fractionRowS1
  simp_rw [sum_mul, ite_mul, zero_mul, hcond]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Coprime c
  · rw [if_pos hd]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d c).2 hd
    rw [sum_eq_single u]
    · rw [if_pos hu.symm, ← hu, ← Units.val_mul, ZMod.inv_coe_unit]
    · intro v _ hv
      exact if_neg (fun he => hv (Units.ext (he.symm.trans hu.symm)))
    · simp
  · rw [if_neg hd]
    exact sum_eq_zero fun u _ => if_neg (fun hu => hd ((ZMod.isUnit_iff_coprime d c).1 ⟨u, hu.symm⟩))

def bfiPoissonWeight (D c : ℝ) (j : ℤ) : ℂ :=
  (D / c) • (𝓕 dyadicCutoffSchwartz) ((D / c) * j)

/-- Exact finite Fourier coefficient of the inverse along a unit progression.
The inverse of `r` stays on the first completed frequency. -/
theorem bfiS1_fourierCoefficient {c : ℕ} [NeZero c] (r : (ZMod c)ˣ) (j n : ℤ) :
    (∑ u : (ZMod c)ˣ, ZMod.stdAddChar ((j : ZMod c)*(u : ZMod c)) *
      ZMod.stdAddChar ((n : ZMod c)*(↑((r*u)⁻¹) : ZMod c))) =
      completeKloosterman c ((j : ZMod c)*(↑r⁻¹ : ZMod c)) n := by
  rw [completeKloosterman_eq_sum_units]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft r).symm
  intro v
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft r).surjective v
  rw [(Equiv.mulLeft r).symm_apply_apply u]
  change ZMod.stdAddChar ((j : ZMod c)*(↑r⁻¹ : ZMod c) * ((r*u : (ZMod c)ˣ) : ZMod c) +
      (n : ZMod c)*(↑((r*u)⁻¹) : ZMod c)) = _
  rw [AddChar.map_add_eq_mul, Units.val_mul, mul_assoc (j : ZMod c),
    ← mul_assoc (↑r⁻¹ : ZMod c), ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end
end H1Spectrum
end

section
open Finset MeasureTheory Real Set
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def completedPoissonRow {r : ℕ} (K : ℕ) (w : ℝ → ℂ) (C D : ℝ) (j n : ℤ) : ℂ :=
  ∑ c ∈ twoCuspModuli r 1 K, w ((c.val:ℝ)/C)*bfiPoissonWeight D c.val j*
    completeKloosterman c.val ((j:ZMod c.val)*(r:ZMod c.val)⁻¹) n

end
end H1.ShortC2
end

section
open Finset
open scoped FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
private theorem tail_fourier_residue {c : ℕ} [NeZero c] (a : ZMod c) (j : ℤ) :
    fourier j (((a.val:ℝ)/(c:ℝ)):UnitAddCircle) = ZMod.stdAddChar ((j:ZMod c)*a) := by
  have ha : ((a.val:ℤ):ZMod c) = a := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [fourier_coe_apply]
  conv_rhs => rw [← ha,← Int.cast_mul,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem norm_fractionRowS1_sub_completed_interval_le (A : ℕ) :
    ∃ C > (0:ℝ), ∀ {c : ℕ} [NeZero c] {D : ℝ} (hD : 0 < D)
      (r : (ZMod c)ˣ) (n : ℤ) (J : ℕ),
      ‖fractionRowS1 c D r n-∑ j ∈ Finset.Icc (-(J:ℤ)) (J:ℤ),
        bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n‖ ≤
        C*(c:ℝ)/(1+(D/c)*(J:ℝ))^A := by
  obtain ⟨C,hC,hBound⟩ := dyadicPoissonTail_uniform A
  refine ⟨C,hC,?_⟩
  intro c hc D hD r n J
  let t := D/(c:ℝ)
  let S := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let e (u : (ZMod c)ˣ) := ZMod.stdAddChar ((n:ZMod c)*(↑((r*u)⁻¹):ZMod c))
  let x (u : (ZMod c)ˣ) := ((u:ZMod c).val:ℝ)/(c:ℝ)
  let F (u : (ZMod c)ˣ) (j : ℤ) := bfiPoissonWeight D c j * fourier j (x u:UnitAddCircle)
  let E (u : (ZMod c)ˣ) := ∑' j : ℤ, dyadicPoissonTail t (x u) J j
  have hc₀ : (0:ℝ) < c := Nat.cast_pos.2 (NeZero.pos c)
  have ht : 0 < t := div_pos hD hc₀
  have hS : (0:ℤ) ∈ S := mem_Icc.2 ⟨neg_nonpos.2 (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
  have hTerms (u : (ZMod c)ˣ) :
      (∑ m ∈ dyadicCutoffNatSupport D, if Int.ModEq c (m:ℤ) ((u:ZMod c).val:ℤ)
        then (scaledDyadicCutoff D m:ℂ) else 0) = (∑ j ∈ S, F u j)+E u := by
    rw [scaledDyadicCutoff_progression_eq_tsum hD (NeZero.pos c)]
    have h := scaledDyadicCutoff_poisson_mainTerm hD hc₀ ((u:ZMod c).val:ℝ)
    have hZero : bfiPoissonWeight D c 0 = (D/(c:ℝ)) • (𝓕 dyadicCutoffSchwartz) 0 := by simp [bfiPoissonWeight]
    rw [← hZero] at h
    change (∑' z : ℤ,(scaledDyadicCutoff D ((u:ZMod c).val+(c:ℝ)*z):ℂ))-bfiPoissonWeight D c 0 =
      ∑' j : ℤ, dyadicCutoffPoissonRemainder t (x u) j at h
    rw [dyadicPoissonRemainder_eq_truncation ht (x u) J] at h
    have hSum : (∑ j ∈ S, dyadicCutoffPoissonRemainder t (x u) j) =
        (∑ j ∈ S,F u j)-bfiPoissonWeight D c 0 := by
      have hEq (j : ℤ) : dyadicCutoffPoissonRemainder t (x u) j =
          F u j - if j = 0 then bfiPoissonWeight D c 0 else 0 := by
        by_cases hj : j = 0 <;> simp [dyadicCutoffPoissonRemainder,F,bfiPoissonWeight,hj,t]
      simp_rw [hEq,sum_sub_distrib,sum_ite_eq',hS,if_true]
    rw [hSum] at h
    dsimp only [E]
    exact (eq_add_of_sub_eq h).trans (by ring)
  have hFinite : (∑ u : (ZMod c)ˣ,(∑ j ∈ S,F u j)*e u) =
      ∑ j ∈ S,bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n := by
    simp only [Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← bfiS1_fourierCoefficient r j n,mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [F,e,x,tail_fourier_residue,mul_assoc]
  have hRow : fractionRowS1 c D r n =
      (∑ j ∈ S,bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n)+
      ∑ u : (ZMod c)ˣ,E u*e u := by
    simp only [fractionRowS1,hTerms]
    change (∑ u : (ZMod c)ˣ,((∑ j ∈ S,F u j)+E u)*e u) = _
    simp only [add_mul,sum_add_distrib,hFinite]
  change ‖fractionRowS1 c D r n-∑ j ∈ S,bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n‖ ≤ _
  rw [hRow,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : (ZMod c)ˣ,C/(1+t*J)^A := by
      apply sum_le_sum
      intro u _
      rw [norm_mul,show ‖e u‖ = 1 from Circle.norm_coe _,mul_one]
      exact (hBound t ht (x u) J).2
    _ ≤ (c:ℝ)*(C/(1+t*J)^A) := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) (by positivity)
    _ = _ := by dsimp only [t]; ring

end
end H1Spectrum
end

section
open Finset
open scoped FourierTransform
open H1Head.Pascadi
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
def bfiPoissonZeroFactor (D : ℝ) : ℂ :=
  (D:ℂ) * (𝓕 dyadicCutoffSchwartz) 0

theorem bfiPoisson_zero_term_eq {c : ℕ} [NeZero c] (D : ℝ) (r : (ZMod c)ˣ) (n : ℤ) :
    bfiPoissonWeight D c 0 * completeKloosterman c ((0:ZMod c)*(↑r⁻¹ : ZMod c)) n =
      bfiPoissonZeroFactor D * ramanujan c n/(c:ℂ) := by
  have h := bfiS1_fourierCoefficient r 0 n
  simp only [Int.cast_zero,zero_mul,AddChar.map_zero_eq_one,one_mul] at h
  have he : completeKloosterman c 0 n = ramanujan c n :=
    h.symm.trans (ramanujan_eq_unit_sum n r).symm
  rw [zero_mul,he,bfiPoissonWeight,bfiPoissonZeroFactor]
  simp only [Int.cast_zero,mul_zero,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem norm_bfiPoisson_zero_box_sq_le {ι : Type*} (T : Finset ι) (β : ι → ℂ)
    (n : ι → ℤ) (hn : ∀ i ∈ T, n i ≠ 0) (Q : ι → Finset ℕ)
    {L U : ℕ} (hL : 0 < L) (hQ : ∀ i ∈ T, Q i ⊆ Finset.Icc L U)
    (w : ι → ℕ → ℂ) (hw : ∀ i ∈ T, ∀ c ∈ Q i, ‖w i c‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (hDiv : ∀ i ∈ T, ((n i).natAbs.divisors.card:ℝ) ≤ A) (D : ℝ) :
    ‖∑ i ∈ T, β i * (∑ c ∈ Q i, w i c *
      (bfiPoissonZeroFactor D * ramanujan c (n i)/(c:ℂ)))‖^2 ≤
      (‖bfiPoissonZeroFactor D‖*((U:ℝ)/L)*A)^2 * (T.card:ℝ) * ∑ i ∈ T, ‖β i‖^2 := by
  let F := bfiPoissonZeroFactor D
  let B := ‖F‖*((U:ℝ)/L)*A
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hA
  have hRow (i : ι) (hi : i ∈ T) :
      ‖∑ c ∈ Q i, w i c * (F*ramanujan c (n i)/(c:ℂ))‖ ≤ B := by
    calc
      _ = ‖F‖*‖∑ c ∈ Q i, w i c*ramanujan c (n i)/(c:ℂ)‖ := by
        rw [← norm_mul,mul_sum]
        congr 1
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ ‖F‖*(((U:ℝ)/L)*((n i).natAbs.divisors.card:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (norm_weighted_ramanujan_div_le (Q i) hL (hQ i hi) (hn i hi) (w i) (hw i hi)) (norm_nonneg _)
      _ ≤ B := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDiv i hi)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (norm_nonneg _)).trans_eq (by dsimp only [B]; ring)
  have hNorm :
      ‖∑ i ∈ T, β i * (∑ c ∈ Q i, w i c*(F*ramanujan c (n i)/(c:ℂ)))‖ ≤
        B*(∑ i ∈ T, ‖β i‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum (fun i hi => by
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hRow i hi) (norm_nonneg _))
  have hCauchy : (∑ i ∈ T, ‖β i‖)^2 ≤ (T.card:ℝ)*(∑ i ∈ T, ‖β i‖^2) := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      (sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => ‖β i‖))
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hCauchy (sq_nonneg B)).trans_eq (by simp only [B,F,mul_assoc])

end
end H1Spectrum
end

section
open Finset
open H1Spectrum TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
theorem bfiSection8_smoothD_eq_fractionRow {c z : ℕ} [NeZero c] (hcop : c.Coprime z) (D : ℝ) (y : ℤ) :
    (∑ d ∈ dyadicCutoffNatSupport D,(scaledDyadicCutoff D d:ℂ)*TwinH2.MaynardW4.phase c z y d) =
      fractionRowS1 c D (ZMod.unitOfCoprime z hcop.symm) y := by
  rw [fractionRowS1_eq_original]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Coprime c
  · have hu : IsUnit (((d:ℤ):ZMod c)) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime d c).2 hd
    rw [if_pos hd,TwinH2.MaynardW4.phase_eq_inverse c z y (d:ℤ) hcop hu,
      Int.cast_natCast,ZMod.coe_unitOfCoprime,mul_comm (d:ZMod c)]
  · have hnd : ¬ IsUnit (d:ZMod c) := fun h => hd ((ZMod.isUnit_iff_coprime d c).1 h)
    simp only [if_neg hd,TwinH2.MaynardW4.phase,dif_neg (NeZero.ne c),if_pos hcop,
      reciprocalPhase,Int.cast_natCast,if_neg hnd,mul_zero]

theorem norm_bfiSection8_smoothD_sub_completed_le (A : ℕ) :
    ∃ C > (0:ℝ), ∀ {c z : ℕ} [NeZero c] (hcop : c.Coprime z) {D : ℝ} (hD : 0 < D)
      (y : ℤ) (J : ℕ),
      let u := ZMod.unitOfCoprime z hcop.symm
      ‖(∑ d ∈ dyadicCutoffNatSupport D,(scaledDyadicCutoff D d:ℂ)*TwinH2.MaynardW4.phase c z y d)-
        (∑ j ∈ Finset.Icc (-(J:ℤ)) (J:ℤ),
          bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑u⁻¹:ZMod c)) y)‖ ≤
        C*(c:ℝ)/(1+(D/c)*(J:ℝ))^A := by
  obtain ⟨C,hC,h⟩ := norm_fractionRowS1_sub_completed_interval_le A
  refine ⟨C,hC,?_⟩
  intro c z hc hcop D hD y J
  dsimp only
  rw [bfiSection8_smoothD_eq_fractionRow hcop]
  exact h hD (ZMod.unitOfCoprime z hcop.symm) y J

end
end H1Transfer
end

section
open Finset Real H1Spectrum H1.ShortC2
namespace H1Transfer
noncomputable section
theorem bfi_completion_card_le {R N : ℕ} {T : Finset (ℤ × ℕ)}
    (hT : ∀ p ∈ T, p.1 ≠ 0 ∧ p.1.natAbs ≤ N ∧ 0 < p.2 ∧ p.2 ≤ R) :
    T.card ≤ 2*N*R := by
  let S := Icc (-(N:ℤ)) (N:ℤ)
  have hS (p : ℤ × ℕ) (hp : p ∈ T) : p ∈ S.erase 0 ×ˢ Icc 1 R := by
    obtain ⟨hn,hm,hr,hR⟩ := hT p hp
    have habs : |p.1| ≤ (N:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm
    exact mem_product.2 ⟨mem_erase.2 ⟨hn,mem_Icc.2 (abs_le.1 habs)⟩,mem_Icc.2 ⟨hr,hR⟩⟩
  have hSize : S.card = 2*N+1 := by
    rw [show S = Icc (-(N:ℤ)) (N:ℤ) from rfl,Int.card_Icc]
    omega
  have hZero : (0:ℤ) ∈ S := mem_Icc.2 ⟨by omega,by omega⟩
  refine (card_le_card hS).trans_eq ?_
  rw [card_product,card_erase_of_mem hZero,hSize,Nat.add_sub_cancel,Nat.card_Icc,Nat.add_sub_cancel]

theorem bfi_completion_zero_cost_le {D : ℝ} (hD : 0 ≤ D) {G : ℝ} (hG : 0 ≤ G)
    {R N : ℕ} {T : Finset (ℤ × ℕ)}
    (hT : ∀ p ∈ T, p.1 ≠ 0 ∧ p.1.natAbs ≤ N ∧ 0 < p.2 ∧ p.2 ≤ R) :
    6*‖bfiPoissonZeroFactor D‖*G*sqrt (T.card:ℝ) ≤
      (6*sqrt 2*‖bfiPoissonZeroFactor 1‖)*G*(D*sqrt ((R:ℝ)*N)) := by
  have hcard : (T.card:ℝ) ≤ 2*((R:ℝ)*N) := by
    have h : (T.card:ℝ) ≤ 2*(N:ℝ)*R := by exact_mod_cast bfi_completion_card_le hT
    convert h using 1 <;> ring
  have hFactor : bfiPoissonZeroFactor D = (D:ℂ)*bfiPoissonZeroFactor 1 := by
    simp only [bfiPoissonZeroFactor,Complex.ofReal_one,one_mul]
  rw [hFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hD]
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hcard) (by positivity)).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

end
end H1Transfer
end

section
open Finset H1Spectrum H1.ShortC2 H1Head.BFI H1Head.Pascadi TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
def bfiSection8PoissonWeight (w : ℝ → ℝ) (C D : ℝ) (c d : ℕ) : ℝ :=
  w ((c:ℝ)/C)*scaledDyadicCutoff D d

theorem bfiSection8_sum_coprime_moduli (r K : ℕ) (F : ℕ → ℂ) :
    (∑ c ∈ ((Icc 1 K).filter fun c => r.Coprime c), F c) =
      ∑ c ∈ twoCuspModuli r 1 K, F c.val := by
  symm
  apply sum_bij (fun c _ => c.val)
  · intro c hc
    exact mem_filter.2 ⟨mem_Icc.2 ⟨c.property.1,(mem_twoCuspModuli c).1 hc⟩,c.property.2.2⟩
  · intro c _ d _ h
    exact Subtype.ext h
  · intro c hc
    obtain ⟨hc',hcop⟩ := mem_filter.1 hc
    obtain ⟨hc₁,hcK⟩ := mem_Icc.1 hc'
    let z : TwoCuspModulus r 1 := ⟨c,hc₁,one_dvd c,hcop⟩
    exact ⟨z,(mem_twoCuspModuli z).2 hcK,rfl⟩
  · intros
    rfl

private theorem bfiSection8_weightedRect_eq_coprime (w : ℝ → ℝ) (C D : ℝ)
    (K r : ℕ) (n : ℤ) :
    bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
      (bfiSection8PoissonWeight w C D) r n =
      ∑ c ∈ twoCuspModuli r 1 K, (w ((c.val:ℝ)/C):ℂ)*
        (∑ d ∈ dyadicCutoffNatSupport D, (scaledDyadicCutoff D d:ℂ)*
          TwinH2.MaynardW4.phase c.val r n d) := by
  let F (c : ℕ) := (w ((c:ℝ)/C):ℂ)*
    (∑ d ∈ dyadicCutoffNatSupport D, (scaledDyadicCutoff D d:ℂ)*TwinH2.MaynardW4.phase c r n d)
  change _ = ∑ c ∈ twoCuspModuli r 1 K,F c.val
  rw [← bfiSection8_sum_coprime_moduli r K F]
  unfold bfiSection8WeightedRect
  rw [sum_filter]
  apply sum_congr rfl
  intro c hc
  by_cases hcop : r.Coprime c
  · simp only [if_pos hcop,bfiSection8PoissonWeight,Complex.ofReal_mul,mul_assoc,mul_sum,F]
  · have h : ¬ c.Coprime r := fun hc => hcop hc.symm
    have hc₀ : c ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hc).1
    simp only [if_neg hcop,TwinH2.MaynardW4.phase,dif_neg hc₀,if_neg h,mul_zero,sum_const_zero]

theorem bfiSection8_completedRow_zero (w : ℝ → ℝ) (C D : ℝ) (K r : ℕ) (n : ℤ) :
    completedPoissonRow (r := r) K (fun x => (w x:ℂ)) C D 0 n =
      ∑ c ∈ twoCuspModuli r 1 K, (w ((c.val:ℝ)/C):ℂ)*
        (bfiPoissonZeroFactor D*ramanujan c.val n/(c.val:ℂ)) := by
  unfold completedPoissonRow
  apply sum_congr rfl
  intro c _
  rw [mul_assoc,← twoCuspLevelUnit_inv_eq_level_inv c,Int.cast_zero]
  exact congrArg (fun v : ℂ => (w ((c.val:ℝ)/C):ℂ)*v)
    (bfiPoisson_zero_term_eq D (twoCuspLevelUnit c) n)

def bfiSection8PoissonCost (A K r J : ℕ) (w : ℝ → ℝ) (C D : ℝ) : ℝ :=
  ∑ c ∈ twoCuspModuli r 1 K, |w ((c.val:ℝ)/C)| * (c.val:ℝ)/(1+(D/c.val)*(J:ℝ))^A

theorem norm_bfiSection8_weightedRect_sub_completion_le (A : ℕ) :
    ∃ B > (0:ℝ), ∀ (w : ℝ → ℝ) (C : ℝ) {D : ℝ} (hD : 0 < D) (K r J : ℕ) (n : ℤ),
      ‖bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
          (bfiSection8PoissonWeight w C D) r n-
        ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),completedPoissonRow (r := r) K (fun x => (w x:ℂ)) C D j n‖ ≤
        B*bfiSection8PoissonCost A K r J w C D := by
  obtain ⟨B,hB,hTail⟩ := norm_bfiSection8_smoothD_sub_completed_le A
  refine ⟨B,hB,?_⟩
  intro w C D hD K r J n
  let S := Icc (-(J:ℤ)) (J:ℤ)
  let Z := twoCuspModuli r 1 K
  let row (c : TwoCuspModulus r 1) := ∑ d ∈ dyadicCutoffNatSupport D,
    (scaledDyadicCutoff D d:ℂ)*TwinH2.MaynardW4.phase c.val r n d
  let term (c : TwoCuspModulus r 1) (j : ℤ) := bfiPoissonWeight D c.val j*
    completeKloosterman c.val ((j:ZMod c.val)*(r:ZMod c.val)⁻¹) n
  have hRow (c : TwoCuspModulus r 1) : ‖row c-∑ j ∈ S,term c j‖ ≤
      B*(c.val:ℝ)/(1+(D/c.val)*(J:ℝ))^A := by
    have h := hTail c.property.2.2.symm hD n J
    dsimp only at h
    rw [show ZMod.unitOfCoprime r c.property.2.2 = twoCuspLevelUnit c from rfl,
      twoCuspLevelUnit_inv_eq_level_inv c] at h
    exact h
  rw [bfiSection8_weightedRect_eq_coprime]
  have hReorder : (∑ j ∈ S,completedPoissonRow (r := r) K (fun x => (w x:ℂ)) C D j n) =
      ∑ c ∈ Z,(w ((c.val:ℝ)/C):ℂ)*∑ j ∈ S,term c j := by
    unfold completedPoissonRow
    rw [sum_comm]
    exact sum_congr rfl (fun c _ => by simp only [mul_sum,term,mul_assoc])
  rw [hReorder,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  unfold bfiSection8PoissonCost
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hRow c) (abs_nonneg _)).trans_eq (by ring)

theorem bfi_offDiagonal_eq_completed (w : ℝ → ℝ) (C D : ℝ)
    (K₀ J : ℕ) (T : Finset (ℤ × ℕ)) (B : ℤ × ℕ → ℂ) :
    let S := Icc (-(J:ℤ)) (J:ℤ)
    let F := bfiSection8WeightedRect (Icc 1 K₀) (dyadicCutoffNatSupport D)
      (bfiSection8PoissonWeight w C D)
    let G (p : ℤ × ℕ) (j : ℤ) := completedPoissonRow (r := p.2) K₀ (fun x => (w x:ℂ)) C D j p.1
    (∑ p ∈ T,B p*F p.2 p.1) =
      (∑ p ∈ T,B p*G p 0)+
      (∑ p ∈ T,B p*∑ j ∈ S.erase 0,G p j)+
      ∑ p ∈ T,B p*(F p.2 p.1-∑ j ∈ S,G p j) := by
  dsimp only
  rw [add_assoc,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  let G := fun j => completedPoissonRow (r := p.2) K₀ (fun x => (w x:ℂ)) C D j p.1
  let S := Icc (-(J:ℤ)) (J:ℤ)
  have h0 : (0:ℤ) ∈ S := mem_Icc.2 ⟨neg_nonpos.2 (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
  have he := sum_erase_add _ G h0
  change _ * _ = _ * G 0 + (_ * (∑ j ∈ S.erase 0,G j) + _ * (_-∑ j ∈ S,G j))
  rw [← he]
  ring

end
end H1Transfer
end

section
open Finset Real H1.ShortC2 H1Spectrum H1Head.Pascadi
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
theorem norm_bfi_completed_zero_le {C : ℝ} (hC : 0 < C) (D : ℝ) (K : ℕ) (w : ℝ → ℝ)
    (hw : ∀ u ∈ Set.Icc (1/2:ℝ) 3, |w u| ≤ 1) (hws : ∀ u ∉ Set.Icc (1/2:ℝ) 3, w u = 0)
    (T : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ) (hn : ∀ p ∈ T, p.1 ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) (hDiv : ∀ p ∈ T, (p.1.natAbs.divisors.card:ℝ) ≤ A) :
    ‖∑ p ∈ T,β p*completedPoissonRow (r := p.2) K (fun u => (w u:ℂ)) C D 0 p.1‖ ≤
      6*‖bfiPoissonZeroFactor D‖*A*sqrt (T.card:ℝ)*sqrt (∑ p ∈ T,‖β p‖^2) := by
  classical
  let L := ⌈C/2⌉₊
  let U := ⌊3*C⌋₊
  let S (p : ℤ × ℕ) := (twoCuspModuli p.2 1 K).filter (fun c => (c.val:ℝ)/C ∈ Set.Icc (1/2:ℝ) 3)
  let Q (p : ℤ × ℕ) := (S p).image Subtype.val
  have hL : 0 < L := by
    have h := Nat.le_ceil (C/2)
    have h' : (0:ℝ) < L := (by positivity : 0 < C/2).trans_le h
    exact Nat.cast_pos.1 h'
  have hQ (p : ℤ × ℕ) (c : ℕ) (hc : c ∈ Q p) :
      c ∈ Icc L U ∧ (c:ℝ)/C ∈ Set.Icc (1/2:ℝ) 3 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.1 hc
    have h := (mem_filter.1 hv).2
    have hLo : C/2 ≤ (v.val:ℝ) := by
      have h' := (le_div_iff₀ hC).1 h.1
      linarith only [h']
    exact ⟨mem_Icc.2 ⟨Nat.ceil_le.2 hLo,Nat.le_floor ((div_le_iff₀ hC).1 h.2)⟩,h⟩
  have hRow (p : ℤ × ℕ) : completedPoissonRow (r := p.2) K (fun u => (w u:ℂ)) C D 0 p.1 =
      ∑ c ∈ Q p,(w ((c:ℝ)/C):ℂ)*(bfiPoissonZeroFactor D*ramanujan c p.1/(c:ℂ)) := by
    rw [bfiSection8_completedRow_zero,sum_image (fun _ _ _ _ he => Subtype.ext he)]
    have hSub : S p ⊆ twoCuspModuli p.2 1 K := filter_subset _ _
    symm
    apply sum_subset hSub
    intro c hc hnc
    have hOut : (c.val:ℝ)/C ∉ Set.Icc (1/2:ℝ) 3 := fun h => hnc (mem_filter.2 ⟨hc,h⟩)
    simp only [hws _ hOut,Complex.ofReal_zero,zero_mul]
  simp_rw [hRow]
  have h := norm_bfiPoisson_zero_box_sq_le T β Prod.fst hn Q hL
    (fun p _ c hc => (hQ p c hc).1) (fun _ c => (w ((c:ℝ)/C):ℂ))
    (fun p _ c hc => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw _ (hQ p c hc).2)
    hA hDiv D
  have hRatio : (U:ℝ)/(L:ℝ) ≤ 6 := by
    apply (div_le_iff₀ (Nat.cast_pos.2 hL)).2
    have hLow := Nat.le_ceil (C/2)
    exact (Nat.floor_le (show 0 ≤ 3*C by positivity)).trans (by linarith only [hLow])
  have hNonneg : 0 ≤ ‖bfiPoissonZeroFactor D‖*((U:ℝ)/L)*A := by positivity
  have h₀ := le_sqrt_of_sq_le h
  refine h₀.trans ?_
  rw [sqrt_mul (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),sqrt_mul (sq_nonneg _),sqrt_sq hNonneg]
  have hCost : ‖bfiPoissonZeroFactor D‖*((U:ℝ)/L)*A ≤ 6*‖bfiPoissonZeroFactor D‖*A :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (norm_nonneg _)) hA).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCost (sqrt_nonneg _)) (sqrt_nonneg _)

private theorem bfiSection8PoissonCost_le (A K r J : ℕ) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (w : ℝ → ℝ) (hw : ∀ u ∈ Set.Icc (1/2:ℝ) 3, |w u| ≤ 1)
    (hws : ∀ u ∉ Set.Icc (1/2:ℝ) 3, w u = 0) :
    bfiSection8PoissonCost A K r J w C D ≤ 9*C^2/(1+(D/(3*C))*(J:ℝ))^A := by
  classical
  let S := (twoCuspModuli r 1 K).filter (fun c => (c.val:ℝ)/C ∈ Set.Icc (1/2:ℝ) 3)
  let f (c : TwoCuspModulus r 1) := |w ((c.val:ℝ)/C)| * (c.val:ℝ)/(1+(D/c.val)*(J:ℝ))^A
  have hC' (c : TwoCuspModulus r 1) (hc : c ∈ S) : (c.val:ℝ) ≤ 3*C :=
    (div_le_iff₀ hC).1 (mem_filter.1 hc).2.2
  have hCard : (S.card:ℝ) ≤ 3*C := by
    have hInj : Set.InjOn (fun c : TwoCuspModulus r 1 => c.val) S := fun _ _ _ _ he => Subtype.ext he
    have hSub : S.image Subtype.val ⊆ Icc 1 ⌊3*C⌋₊ := by
      intro n hn
      obtain ⟨c,hc,rfl⟩ := mem_image.1 hn
      exact mem_Icc.2 ⟨c.property.1,Nat.le_floor (hC' c hc)⟩
    have h := (card_image_of_injOn hInj).symm.le.trans (card_le_card hSub)
    have h' : S.card ≤ ⌊3*C⌋₊ := by simpa using h
    exact (by exact_mod_cast h' : (S.card:ℝ) ≤ (⌊3*C⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
  have he : bfiSection8PoissonCost A K r J w C D = ∑ c ∈ S,f c := by
    symm
    apply sum_subset (filter_subset _ _)
    intro c hc hnc
    have hOut : (c.val:ℝ)/C ∉ Set.Icc (1/2:ℝ) 3 := fun h => hnc (mem_filter.2 ⟨hc,h⟩)
    simp only [f,hws _ hOut,abs_zero,zero_mul,zero_div]
  rw [he]
  have hPos : 0 < (1+(D/(3*C))*(J:ℝ))^A := by positivity
  calc
    _ ≤ ∑ _c ∈ S,(3*C)/(1+(D/(3*C))*(J:ℝ))^A := by
      apply sum_le_sum
      intro c hc
      have hD' : D/(3*C) ≤ D/(c.val:ℝ) := div_le_div_of_nonneg_left hD.le (Nat.cast_pos.2 c.property.1) (hC' c hc)
      have h := hw _ (mem_filter.1 hc).2
      have hh : |w ((c.val:ℝ)/C)| * (c.val:ℝ) ≤ 3*C :=
        ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (one_mul _)).trans (hC' c hc)
      exact div_le_div₀ (by positivity) hh hPos (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg J))) A)
    _ ≤ (3*C)*((3*C)/(1+(D/(3*C))*(J:ℝ))^A) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [← mul_div_assoc]; ring

theorem norm_bfi_completed_truncation_le (A : ℕ) :
    ∃ B > (0:ℝ), ∀ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (K J : ℕ) (w : ℝ → ℝ)
      (hw : ∀ u ∈ Set.Icc (1/2:ℝ) 3, |w u| ≤ 1) (hws : ∀ u ∉ Set.Icc (1/2:ℝ) 3, w u = 0)
      (T : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ),
      ‖∑ p ∈ T,β p*(bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
        (bfiSection8PoissonWeight w C D) p.2 p.1 - ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),
        completedPoissonRow (r := p.2) K (fun u => (w u:ℂ)) C D j p.1)‖ ≤
      B*(C^2/(1+(D/(3*C))*(J:ℝ))^A)*sqrt (T.card:ℝ)*sqrt (∑ p ∈ T,‖β p‖^2) := by
  obtain ⟨B,hB,hTail⟩ := norm_bfiSection8_weightedRect_sub_completion_le A
  refine ⟨9*B,by positivity,?_⟩
  intro C D hC hD K J w hw hws T β
  let V := C^2/(1+(D/(3*C))*(J:ℝ))^A
  let f (p : ℤ × ℕ) := bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
    (bfiSection8PoissonWeight w C D) p.2 p.1 - ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),
      completedPoissonRow (r := p.2) K (fun u => (w u:ℂ)) C D j p.1
  change ‖∑ p ∈ T,β p*f p‖ ≤ 9*B*V*sqrt (T.card:ℝ)*sqrt (∑ p ∈ T,‖β p‖^2)
  have h (p : ℤ × ℕ) : ‖f p‖ ≤ 9*B*V := (hTail w C hD K p.2 J p.1).trans
    ((mul_le_mul_of_nonneg_left (bfiSection8PoissonCost_le A K p.2 J hC hD w hw hws) hB.le).trans_eq (by dsimp only [V]; ring))
  have hCauchy : (∑ p ∈ T,‖β p‖) ≤ sqrt (T.card:ℝ)*sqrt (∑ p ∈ T,‖β p‖^2) := by
    rw [← sqrt_mul (Nat.cast_nonneg _)]
    apply le_sqrt_of_sq_le
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      (sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun p => ‖β p‖))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ T,(9*B*V)*‖β p‖ := sum_le_sum (fun p _ => by
      rw [norm_mul,mul_comm (9*B*V)]
      exact mul_le_mul_of_nonneg_left (h p) (norm_nonneg _))
    _ ≤ (9*B*V)*(sqrt (T.card:ℝ)*sqrt (∑ p ∈ T,‖β p‖^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hCauchy (by dsimp only [V]; positivity)
    _ = _ := by ring

end
end H1Transfer
end

noncomputable section
open Finset Filter Real H1.ShortC2 H1Spectrum H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical BigOperators FourierTransform SchwartzMap
namespace Physical193
def visibleRow (w:ℝ→ℝ) (C D:ℝ) (K:ℕ) (p:ℤ×ℕ) (s:ℤ) : ℂ :=
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  ∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i

theorem row_eq (w:ℝ→ℝ) (C D:ℝ) (K:ℕ) (p:ℤ×ℕ) (s:ℤ) :
    visibleRow w C D K p s = completedPoissonRow (r:=p.2) K (fun x=>(w x:ℂ)) C D s p.1 := by
  classical
  have hf (v:ℝ) : (𝓕 dyadicCutoffSchwartz) v = (𝓕 (fun x:ℝ=>(dyadicBump x:ℂ))) v := by
    rw [SchwartzMap.fourier_coe] <;> rfl
  unfold visibleRow completedPoissonRow
  dsimp only
  rw [H1Transfer.bfiSection8_sum_coprime_moduli]
  apply sum_congr rfl
  intro c _
  have hc : c.val≠0 := c.property.1.ne'
  simp only [dif_neg hc,bfiPoissonWeight,completeKloosterman,reciprocalPhase,hf] <;> rfl

theorem zero_and_tail :
  ∃ z≥(0:ℝ),∃ A≥(0:ℝ),∀ w:ℝ→ℝ,(∀ u∈Set.Icc (1/2:ℝ) 3,|w u|≤1)→
  (∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→∀ B:ℝ,1≤B→∀ C D:ℝ,1≤C→1≤D→∀ R N J K:ℕ,
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(i j z:ℕ)(y:ℤ):ℂ:=(
  if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
  if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
  ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
  else 0));
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  ‖(∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
  ((w ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1))-(∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i)‖≤(z*(B*(N:ℝ)^(1/1000000:ℝ))*(D*sqrt ((R:ℝ)*N))+A*((C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N))))*sqrt (∑ p∈T,‖a p‖^2) := by
  classical
  let e:ℝ:=1/1000000
  have he : 0<e := by norm_num [e]
  obtain ⟨A,hA,hdv⟩ := H1Head.divisorCard_powerEnvelope e he
  obtain ⟨L,hL,htail⟩ := norm_bfi_completed_truncation_le 8
  let z:ℝ:=6*sqrt 2*‖bfiPoissonZeroFactor 1‖*A
  have hz : 0≤z := by dsimp only [z]; positivity
  refine ⟨z,hz,L,hL.le,?_⟩
  intro w hw hws B hB C D hC hD R N J K T a hT
  let q:=Icc (-(J:ℤ)) (J:ℤ)
  let row (p:ℤ×ℕ):=bfiSection8WeightedRect (Icc 1 K) (dyadicCutoffNatSupport D)
    (bfiSection8PoissonWeight w C D) p.2 p.1
  let v (p:ℤ×ℕ) (s:ℤ):=completedPoissonRow (r:=p.2) K (fun t=>(w t:ℂ)) C D s p.1
  let S:=sqrt (∑ p∈T,‖a p‖^2)
  let U:=∑ p∈T,a p*row p
  let M:=∑ p∈T,a p*∑ s∈q.erase 0,v p s
  let Z₀:=∑ p∈T,a p*v p 0
  let E₀:=∑ p∈T,a p*(row p-∑ s∈q,v p s)
  let d:=D*sqrt ((R:ℝ)*N)
  let t:=C^2/(1+(D/(3*C))*(J:ℝ))^8
  let E:=t*sqrt (2*((R:ℝ)*N))
  have hn : 0≤(N:ℝ)^e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hG : 0≤A*(N:ℝ)^e := mul_nonneg (zero_le_one.trans hA) hn
  have hdv' (p:ℤ×ℕ) (hp:p∈T) : (p.1.natAbs.divisors.card:ℝ)≤A*(N:ℝ)^e :=
    (hdv p.1.natAbs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (hT p hp).2.1) he.le) (zero_le_one.trans hA))
  have CD : 0<C := zero_lt_one.trans_le hC
  have DD : 0<D := zero_lt_one.trans_le hD
  have hzero := norm_bfi_completed_zero_le CD D K w hw hws T a (fun p hp=>(hT p hp).1) hG hdv'
  have hcost := bfi_completion_zero_cost_le DD.le hG hT
  have hzero' : ‖Z₀‖≤(z*(B*(N:ℝ)^e)*d)*S := by
    calc
      ‖Z₀‖≤(6*sqrt 2*‖bfiPoissonZeroFactor 1‖)*(A*(N:ℝ)^e)*d*S :=
        hzero.trans (mul_le_mul_of_nonneg_right hcost (sqrt_nonneg _))
      _=(z*(N:ℝ)^e*d)*S := by dsimp only [z]; ring
      _≤_ := by
        have h' : (N:ℝ)^e≤B*(N:ℝ)^e := le_mul_of_one_le_left hn hB
        have hdn : 0≤d := mul_nonneg DD.le (sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h' hz) hdn) (sqrt_nonneg _)
  have hcard : (T.card:ℝ)≤2*((R:ℝ)*N) := by
    have h:(T.card:ℝ)≤2*(N:ℝ)*R := by exact_mod_cast bfi_completion_card_le hT
    nlinarith only [h]
  have ht : 0≤t := by dsimp only [t]; positivity
  have htail' : ‖E₀‖≤L*E*S := by
    calc
      ‖E₀‖≤L*t*sqrt (T.card:ℝ)*S := htail CD DD K J w hw hws T a
      _≤L*t*sqrt (2*((R:ℝ)*N))*S := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hcard) (mul_nonneg hL.le ht)) (sqrt_nonneg _)
      _=L*E*S := by dsimp only [E]; ring
  have split : U=Z₀+M+E₀ := bfi_offDiagonal_eq_completed w C D K J T a
  have split' : U-M=Z₀+E₀ := by rw [split]; ring
  change ‖U-(∑ p∈T,a p*∑ s∈q.erase 0,visibleRow w C D K p s)‖≤(z*(B*(N:ℝ)^e)*d+L*E)*S
  simp_rw [row_eq]
  change ‖U-M‖≤_
  rw [split']
  calc
    _≤‖Z₀‖+‖E₀‖ := norm_add_le _ _
    _≤(z*(B*(N:ℝ)^e)*d)*S+L*E*S := add_le_add hzero' htail'
    _=_ := by ring
end Physical193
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

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := Physical193.zero_and_tail
