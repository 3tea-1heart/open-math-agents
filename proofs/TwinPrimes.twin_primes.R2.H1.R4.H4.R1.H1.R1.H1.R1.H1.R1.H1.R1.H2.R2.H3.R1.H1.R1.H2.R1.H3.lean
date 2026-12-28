import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib
namespace E10Native
namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1ShellCounts
end H1ShellCounts
namespace H1Spectrum
end H1Spectrum
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
end
end H1AWu
end

section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
theorem rpow_chenAngle {x u : ℝ} {p : ℕ} (hx : 1 < x) (hu : 0 < u) (hp : 0 < p) :
    x^(u*chenAngle x u p) = (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  have he : log x*(u*chenAngle x u p) = log (p : ℝ) := by
    unfold chenAngle
    field_simp [hu.ne',(log_pos hx).ne']
  rw [he,exp_log hp']
end
end H1AWu
end

section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
/-- The dyadic label of the merged original cofactor r*h. -/
def hardHBCofactorDyadicIndex (s : ℕ) : ℕ := Nat.log 2 s
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
theorem hardHBCofactorDyadicIndex_mem {s : ℕ} (hs : 0 < s) :
    s ∈ Ico (2^hardHBCofactorDyadicIndex s) (2*2^hardHBCofactorDyadicIndex s) := by
  apply mem_Ico.mpr
  refine ⟨Nat.pow_log_le_self 2 hs.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s
end H1Tail.TypeIII
end
end

section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
/-- A finite shell-wide set containing every original tail mark. -/
def tailPrimeBand (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end

section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end

section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
/-- The first mark belongs to Q<q≤2Q. The cofactor uses the separate
half-open convention R≤r*h<2R of the Type III estimate. -/
def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
theorem hardHBWuFirstDyadicIndex_mem {q : ℕ} (hq : 2 ≤ q) :
    q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hardHBCofactorDyadicIndex_mem
    (s := q-1) (by omega : 0 < q-1))
  change 2^hardHBWuFirstDyadicIndex q ≤ q-1 at hl
  change q-1 < 2*2^hardHBWuFirstDyadicIndex q at hu
  exact mem_Ioc.mpr ⟨by omega,by omega⟩
end H1Tail.TypeIII
end
end

section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
  (tailPrimeBand x).filter (fun q : ℕ => 2*x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ x^2)
end H1Tail
end
end

section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b : ℝ) : Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end

section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
def bottom (x a : ℝ) := max (x^a) ((2*x)^(1/3 : ℝ))
end H1Tail.Uniform
end
end

section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
theorem box_interval {x a b : ℝ} (hx : 1 < x) (hb : b ≤ 2/5) :
    box x a b = (Ioc ⌊bottom x a⌋₊ ⌊x^b⌋₊).filter Nat.Prime := by
  have hx₀ := zero_lt_one.trans hx
  have hbot : 0 ≤ bottom x a := le_max_of_le_left (rpow_nonneg hx₀.le _)
  have ht : 0 < (2*x)^(1/3 : ℝ) := by positivity
  have he : ((2*x)^(1/3 : ℝ))^3 = 2*x := by
    rw [← rpow_natCast,← rpow_mul (by positivity : 0 ≤ 2*x)]
    norm_num
  have hxb : x^b ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (by linarith : b ≤ 1)
  have h5 : (x^b)^5 ≤ x^2 := by
    rw [← rpow_natCast,← rpow_mul hx₀.le,← rpow_two]
    exact rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  have htq {q : ℕ} (hq : q.Prime) : x^(markTime x q) = (q : ℝ) := by
    simpa only [one_mul,markTime] using rpow_chenAngle hx zero_lt_one hq.pos
  ext q
  rw [box,mem_filter,mem_filter,mem_Ioc,Nat.floor_lt hbot,Nat.le_floor_iff (rpow_nonneg hx₀.le _)]
  constructor
  · rintro ⟨hQ,ha,hb'⟩
    obtain ⟨hh,h₃,_⟩ := mem_filter.mp hQ
    have hq := (mem_filter.mp hh).2.1
    refine ⟨⟨max_lt ?_ ?_,?_⟩,hq⟩
    · exact (rpow_lt_rpow_of_exponent_lt hx ha).trans_eq (htq hq)
    · apply lt_of_not_ge
      intro h
      have h' := pow_le_pow_left₀ (Nat.cast_nonneg q) h 3
      linarith only [h',he,h₃]
    · exact (htq hq).symm.le.trans (rpow_le_rpow_of_exponent_le hx.le hb')
  · rintro ⟨⟨hlo,hhi⟩,hq⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hlo
    have h₃ : 2*x < (q : ℝ)^3 := he.symm.trans_lt (pow_lt_pow_left₀ h₂ ht.le (by decide))
    have h₅ := (pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 5).trans h5
    have hN : q ≤ ⌊2*x+2⌋₊ := Nat.le_floor ((hhi.trans hxb).trans (by linarith))
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hN⟩,hq,
      by linarith only [h₃,hx₀],h₅.trans (pow_le_pow_left₀ hx₀.le (by linarith) _)⟩,h₃,h₅⟩,
      (rpow_lt_rpow_left_iff hx).mp (h₁.trans_eq (htq hq).symm),
      (rpow_le_rpow_left_iff hx).mp ((htq hq).le.trans hhi)⟩
end H1Tail.Uniform
end
end

end E10Native
/-!
Sum the balanced rectangles at one Heath–Brown order.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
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
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.TypeIII.ThreeLong
end H1Tail.TypeIII.ThreeLong
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.Linnik
end TwinH2.Linnik

namespace StrictBalancedA3ProfileIsolated
/-!
Split the signed moduli while preserving their residue kernel.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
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
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
theorem rpow_chenAngle : ∀ {x u : ℝ} {p : ℕ} (hx : 1 < x) (hu : 0 < u) (hp : 0 < p), x^(u*chenAngle x u p) = (p : ℝ) := @E10Native.H1AWu.rpow_chenAngle
end
end H1AWu
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
def tailPrimeBand (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end
/- H1TailRevisedInterior -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
  (tailPrimeBand x).filter (fun q : ℕ => 2*x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ x^2)
end H1Tail
end
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t : ℝ) : ℝ := (2-4*t)/3-1/1000000
def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b : ℝ) : Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end
/- H1WuRootMarks -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
def bottom (x a : ℝ) := max (x^a) ((2*x)^(1/3 : ℝ))
theorem box_interval : ∀ {x a b : ℝ} (hx : 1 < x) (hb : b ≤ 2/5), box x a b = (Ioc ⌊bottom x a⌋₊ ⌊x^b⌋₊).filter Nat.Prime := @E10Native.H1Tail.Uniform.box_interval
end H1Tail.Uniform
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
structure Band where
  a : ℝ
  b : ℝ
  lo : 1/3 ≤ a
  lt : a < b
  hi : b ≤ 2/5
  narrow : b-a ≤ 1/100000000
end H1Tail.Flow
end
end
/- H1BTypeIIIHardHBLabelReturn -/
section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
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
/- H1BTypeIIIHardHBWuGridBridge -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIWuDyadicLabels -/
section
noncomputable section
open Filter
namespace H1Tail.TypeIII
def wuMarkExponent (x : ℝ) (q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log x
def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
  min (2/5) (max (1/3) (wuMarkExponent x Q))
theorem wuTailBoxExponent_mem (x : ℝ) (Q : ℕ) :
    1/3 ≤ wuTailBoxExponent x Q ∧ wuTailBoxExponent x Q ≤ 2/5 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
private theorem wu_rpow_log_ratio {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x^(Real.log y/Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),
    show Real.log x*(Real.log y/Real.log x) = Real.log y by
      field_simp [(Real.log_pos hx).ne'], Real.exp_log hy]
theorem wuTailMark_scale_of_band {x : ℝ} {q : ℕ} (hx : 1 < x)
    (hlo : x ≤ (q : ℝ)^3) (hhi : (q : ℝ)^5 ≤ (2*x)^2) :
    x^(1/3 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^(2/5 : ℝ) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx.le
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  constructor
  · calc
      x^(1/3 : ℝ) ≤ ((q : ℝ)^3)^(1/3 : ℝ) :=
        Real.rpow_le_rpow hx₀ hlo (by norm_num)
      _ = q := by rw [← Real.rpow_natCast_mul hq₀ 3]; norm_num
  · calc
      (q : ℝ) = ((q : ℝ)^5)^(1/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul hq₀ 5]; norm_num
      _ ≤ ((2*x)^2)^(1/5 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hq₀ _) hhi (by norm_num)
      _ = (2*x)^(2/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul (mul_nonneg (by norm_num) hx₀) 2]; norm_num
      _ = 2^(2/5 : ℝ)*x^(2/5 : ℝ) := Real.mul_rpow (by norm_num) hx₀
      _ ≤ 2*x^(2/5 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx₀ _)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2/5 : ℝ) ≤ 1))
theorem wuTailBoxExponent_mark {x : ℝ} {Q q : ℕ} (hx : 1 < x)
    (hQq : Q < q) (hqQ : q ≤ 2*Q) (hlo : x^(1/3 : ℝ) ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ 2*x^(2/5 : ℝ)) :
    let t := wuTailBoxExponent x Q
    x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
      wuMarkExponent x q ≤ t+Real.log 2/Real.log x := by
  let t := wuTailBoxExponent x Q
  change x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
    wuMarkExponent x q ≤ t+Real.log 2/Real.log x
  have hQ : 0 < Q := by omega
  have hq : 0 < q := hQ.trans hQq
  have hXQ : x^(wuMarkExponent x Q) = (Q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hQ)
  have hXq : x^(wuMarkExponent x q) = (q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hq)
  have hX2 : x^(Real.log 2/Real.log x) = 2 := wu_rpow_log_ratio hx (by norm_num)
  have hLower : x^t ≤ (q : ℝ) := by
    have h₁ : (1/3 : ℝ) ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rwa [hXq]
    have h₂ : wuMarkExponent x Q ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rw [hXQ, hXq]
      exact_mod_cast hQq.le
    rw [← hXq]
    exact Real.rpow_le_rpow_of_exponent_le hx.le
      ((min_le_right _ _).trans (max_le h₁ h₂))
  have hUpper : (q : ℝ) ≤ 2*x^t := by
    by_cases hcap : max (1/3 : ℝ) (wuMarkExponent x Q) ≤ 2/5
    · dsimp only [t, wuTailBoxExponent]
      rw [min_eq_right hcap]
      have hs : (Q : ℝ) ≤ x^(max (1/3 : ℝ) (wuMarkExponent x Q)) := by
        rw [← hXQ]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right _ _)
      exact (show (q : ℝ) ≤ 2*(Q : ℝ) by exact_mod_cast hqQ).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    · dsimp only [t, wuTailBoxExponent]
      rwa [min_eq_left (le_of_lt (lt_of_not_ge hcap))]
  refine ⟨hLower, hUpper, ?_, ?_⟩
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rwa [hXq]
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [hXq, Real.rpow_add (zero_lt_one.trans hx), hX2, mul_comm]
    exact hUpper
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
theorem hardHBWuFirstDyadicIndex_mem : ∀ {q : ℕ} (hq : 2 ≤ q), q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := @E10Native.H1Tail.TypeIII.hardHBWuFirstDyadicIndex_mem
end H1Tail.TypeIII
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
def cutoff (x : ℝ) (j : ℕ) := min (2/5) (wuTailBoxExponent x (2^j)+κ/50)
def marks (A : Band) (x : ℝ) (j : ℕ) :=
  (Uniform.box x A.a A.b).filter (fun q => hardHBWuFirstDyadicIndex q = j)
def residual (A : Band) (x : ℝ) :=
  (Icc 1 ⌊x^(Uniform.level A.a)⌋₊).filter (fun d => d.Coprime 2)
variable {A : Band} {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
theorem mark_data {q : ℕ} (h : q ∈ marks A x j) :
    q ∈ tailPrimeBand x ∧ hardHBWuInteriorMark x q ∧
    q ∈ Ioc (2^j) (2*2^j) ∧ A.a < wuMarkExponent x q ∧ wuMarkExponent x q ≤ A.b := by
  obtain ⟨hq,he⟩ := mem_filter.mp h
  obtain ⟨hin,hl,hr⟩ := mem_filter.mp hq
  obtain ⟨ht,h₃,h₅⟩ := mem_filter.mp hin
  have hp := (mem_filter.mp ht).2.1
  refine ⟨ht,⟨h₅,h₃⟩,he ▸ hardHBWuFirstDyadicIndex_mem hp.two_le,?_,?_⟩
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hl
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hr
end H1Tail.Flow.PrimeBox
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
def matrix (Q R T U : Finset ℕ) (α β : ℕ → ℝ) (f : ArithmeticFunction ℝ) :=
  ∑ q ∈ Q, ∑ r ∈ R, f r * bilinearDiscrepancy T U α β (-2) (q*r)
end H1Tail.Flow.PrimeBox
end
end
/- H1WuDyad -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def moduli (Q R : Finset ℕ) := (Q ×ˢ R).image (fun p => p.1*p.2)
def lifted (Q R : Finset ℕ) (f : ArithmeticFunction ℝ) (d : ℕ) :=
  ∑ p ∈ (Q ×ˢ R).filter (fun p => p.1*p.2 = d), f p.2
variable {A : Band} {x : ℝ} {i k q r : ℕ}
theorem mark_scale (hx : 1 < x) (hq : q ∈ marks A x i) :
    let t := wuTailBoxExponent x (2^i)
    q.Prime ∧ q.Coprime 2 ∧ x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ A.b := by
  obtain ⟨ht,hI,hD,_,hb⟩ := mark_data hq
  obtain ⟨hp,h₃,h₅⟩ := (mem_filter.mp ht).2
  obtain ⟨hlo,hhi⟩ := wuTailMark_scale_of_band hx h₃.le h₅
  have he := wuTailBoxExponent_mark hx (mem_Ioc.mp hD).1 (mem_Ioc.mp hD).2 hlo hhi
  refine ⟨hp,(Nat.coprime_primes hp Nat.prime_two).mpr ?_,he.1,he.2.1,he.2.2.1.trans hb⟩
  intro h
  subst q
  have hpp := hI.1
  have hcube := hI.2
  norm_num at hpp hcube
  nlinarith
end H1Tail.Flow.PrimeBox
end
end
/- H1WuTwoSplit -/
section
noncomputable section
open Finset ArithmeticFunction Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail.Flow.PrimeBox.Two
theorem wf_split {f : ArithmeticFunction ℝ} {L Q₁ Q₂ : ℝ}
    (hf : WellFactorable f L) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hQ : Q₁*Q₂ = L) :
    ∃ outer inner : ArithmeticFunction ℝ,
      BoundedOne outer ∧ SupportedAt outer Q₁ ∧ BoundedOne inner ∧ SupportedAt inner Q₂ ∧
      f = outer*inner ∧
      ∀ (mark : ℕ) (F : ℕ → ℝ),
        (∑ d ∈ Icc 1 ⌊L⌋₊, f d*F (mark*d)) =
          ∑ i ∈ Icc 1 ⌊Q₁⌋₊, ∑ j ∈ Icc 1 ⌊Q₂⌋₊, outer i*inner j*F ((mark*i)*j) := by
  obtain ⟨outer,inner,hOuter,hOuterQ,hInner,hInnerQ,hFactor⟩ := hf.2.2.2 Q₁ Q₂ hQ₁ hQ₂ hQ
  refine ⟨outer,inner,hOuter,hOuterQ,hInner,hInnerQ,hFactor,?_⟩
  intro mark F
  let S := Icc 1 ⌊Q₁⌋₊ ×ˢ Icc 1 ⌊Q₂⌋₊
  let D := Icc 1 ⌊L⌋₊
  let prod (p : ℕ × ℕ) := p.1*p.2
  have hMap (p : ℕ × ℕ) (hp : p ∈ S) : prod p ∈ D := by
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hi₀ hj₀,Nat.le_floor (by
      change ((p.1*p.2 : ℕ) : ℝ) ≤ L
      rw [Nat.cast_mul,← hQ]
      exact mul_le_mul ((Nat.cast_le.mpr hi₁).trans (Nat.floor_le (by linarith only [hQ₁])))
        ((Nat.cast_le.mpr hj₁).trans (Nat.floor_le (by linarith only [hQ₂])))
        (Nat.cast_nonneg _) (by linarith only [hQ₁]))⟩
  rw [hFactor]
  calc
    _ = ∑ d ∈ D, ∑ p ∈ d.divisorsAntidiagonal, outer p.1*inner p.2*F (mark*d) := by
      simp only [D,ArithmeticFunction.mul_apply,sum_mul]
    _ = ∑ d ∈ D, ∑ p ∈ S.filter (fun p => prod p = d), outer p.1*inner p.2*F (mark*prod p) := by
      apply sum_congr rfl
      intro d hd
      have hd₀ : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
      have hpSub : S.filter (fun p => prod p = d) ⊆ d.divisorsAntidiagonal := fun p hp =>
        Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hd₀⟩
      calc
        _ = ∑ p ∈ S.filter (fun p => prod p = d), outer p.1*inner p.2*F (mark*d) := by
          symm
          apply sum_subset hpSub
          intro p hp hOut
          obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          by_cases ho : outer p.1 = 0
          · simp [ho]
          by_cases hi : inner p.2 = 0
          · simp [hi]
          have hpos := mul_ne_zero_iff.mp (he.symm ▸ hd₀ : p.1*p.2 ≠ 0)
          exact (hOut (mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos.1,Nat.le_floor (hOuterQ _ ho)⟩,
              mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos.2,Nat.le_floor (hInnerQ _ hi)⟩⟩,he⟩)).elim
        _ = _ := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ S, outer p.1*inner p.2*F (mark*prod p) :=
      sum_fiberwise_of_maps_to hMap (fun p => outer p.1*inner p.2*F (mark*prod p))
    _ = _ := by simp only [S,sum_product,prod,Nat.mul_assoc]
def interval (x u : ℝ) := Icc 1 ⌊x^u⌋₊
theorem interval_bound {x u : ℝ} (hx : 0 < x) {m : ℕ} (hm : m ∈ interval x u) :
    0 < m ∧ (m : ℝ) ≤ x^u :=
  ⟨(mem_Icc.mp hm).1, (Nat.le_floor_iff (rpow_nonneg hx.le _)).mp (mem_Icc.mp hm).2⟩
theorem injective {x u : ℝ} (hx : 1 < x) (hu : u < 1/3) (A : Band) (i : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1*p.2) (↑(marks A x i ×ˢ interval x u) : Set (ℕ × ℕ)) := by
  rintro ⟨p,a⟩ hp ⟨q,b⟩ hq h
  obtain ⟨hp,ha⟩ := mem_product.mp hp
  obtain ⟨hq,hb⟩ := mem_product.mp hq
  obtain ⟨hp',_,hpL,_⟩ := mark_scale hx hp
  change p*a = q*b at h
  have hd : p ∣ q*b := h ▸ dvd_mul_right p a
  have he : p = q := by
    rcases hp'.dvd_mul.mp hd with hq' | hb'
    · exact ((Nat.dvd_prime (mark_scale hx hq).1).mp hq').resolve_left hp'.ne_one
    obtain ⟨hb₀,hbU⟩ := interval_bound (zero_lt_one.trans hx) hb
    have hle := rpow_lt_rpow_of_exponent_lt hx (hu.trans_le (wuTailBoxExponent_mem x (2^i)).1)
    exact ((hbU.trans_lt hle).not_ge (hpL.trans (Nat.cast_le.mpr (Nat.le_of_dvd hb₀ hb')))).elim
  subst q
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp'.pos h)
theorem lift_factor {x u : ℝ} (hx : 1 < x) (hu : u < 1/3)
    {A : Band} {i q r : ℕ} (f : ArithmeticFunction ℝ)
    (hq : q ∈ marks A x i) (hr : r ∈ interval x u) :
    lifted (marks A x i) (interval x u) f (q*r) = f r := by
  have h : (q,r) ∈ marks A x i ×ˢ interval x u := mem_product.mpr ⟨hq,hr⟩
  have he : (marks A x i ×ˢ interval x u).filter (fun p => p.1*p.2 = q*r) = {(q,r)} := by
    ext p
    rw [mem_filter,mem_singleton]
    exact ⟨fun hp => injective hx hu A i hp.1 h hp.2,fun he => he.symm ▸ ⟨h,rfl⟩⟩
  rw [lifted,he,sum_singleton]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuTwoFactor -/
section
noncomputable section
open Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail.Flow.PrimeBox.Two
def discrepancy (T P : Finset ℕ) (α β : ℕ → ℝ) (d : ℕ) :=
  if Int.gcd (-2) d = 1 then bilinearDiscrepancy T P α β (-2) d else 0
theorem factor_matrix {x u b : ℝ} (hx : 1 < x) {A : Band} {i : ℕ}
    (hu : 0 ≤ u) (hu' : u ≤ Uniform.level A.a) (hu'' : u < 1/3)
    (hb : ∀ q ∈ marks A x i, (q : ℝ) ≤ x^b)
    {f : ArithmeticFunction ℝ} (hf : WellFactorable f (x^(Uniform.level A.a))) :
    ∃ (V U : Finset ℕ) (w g : ℕ → ℝ),
      (∀ d ∈ V, 0 < d ∧ (d : ℝ) ≤ x^(b+u)) ∧
      (∀ d ∈ U, 0 < d ∧ (d : ℝ) ≤ x^(Uniform.level A.a-u)) ∧
      (∀ d ∈ V, |w d| ≤ 1) ∧ (∀ d ∈ U, |g d| ≤ 1) ∧
      ∀ (T P : Finset ℕ) (α β : ℕ → ℝ),
        matrix (marks A x i) (residual A x) T P α β f =
        ∑ q ∈ V, ∑ d ∈ U, w q*g d*discrepancy T P α β (q*d) := by
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨a,g,ha,_,hg,_,_,he⟩ := wf_split hf (one_le_rpow hx.le hu)
    (one_le_rpow hx.le (sub_nonneg.mpr hu')) (by rw [← rpow_add hx₀]; congr 1; ring)
  let Q := marks A x i
  let R := interval x u
  refine ⟨moduli Q R,interval x (Uniform.level A.a-u),lifted Q R a,g,?_,
    (fun _ h => interval_bound hx₀ h),?_,(fun d _ => hg d),?_⟩
  · intro d hd
    obtain ⟨⟨q,r⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨hq,hr⟩ := mem_product.mp h
    have hq₀ := (mark_scale hx hq).1.pos
    obtain ⟨hr₀,hr'⟩ := interval_bound hx₀ hr
    refine ⟨Nat.mul_pos hq₀ hr₀,?_⟩
    rw [Nat.cast_mul,rpow_add hx₀]
    exact mul_le_mul (hb q hq) hr' (Nat.cast_nonneg _) (by positivity)
  · intro d hd
    obtain ⟨⟨q,r⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨hq,hr⟩ := mem_product.mp h
    rw [lift_factor hx hu'' a hq hr]
    exact ha _
  intro T P α β
  rw [matrix,moduli,sum_image (injective hx hu'' A i),sum_product]
  apply sum_congr rfl
  intro q hq
  refine Eq.trans ?_ ((he q (discrepancy T P α β)).trans ?_)
  · rw [residual,sum_filter]
    apply sum_congr rfl
    intro d hd
    have hodd : Int.gcd (-2) (q*d : ℕ) = 1 ↔ d.Coprime 2 := by
      change (2 : ℕ).Coprime (q*d) ↔ d.Coprime 2
      rw [Nat.coprime_mul_iff_right,and_iff_right (mark_scale hx hq).2.1.symm,Nat.coprime_comm]
    unfold discrepancy
    simp only [hodd,mul_ite,mul_zero]
  · apply sum_congr rfl
    intro r hr
    rw [lift_factor hx hu'' a hq hr]
    rfl
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEdgeBV -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Uniform
def edge : ℝ := 2/5-1/100000000
end H1Tail.Uniform
end
end
/- H1WuTwoProfile -/
section
noncomputable section
open Filter Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def slack : ℝ := κ/10
def gap : ℝ := 2*(slack/100)
structure Profile (t v L : ℝ) : Prop where
  lo : 1/3 ≤ t
  hi : t ≤ Uniform.edge
  short : t+19*κ/1000 ≤ v
  half : v ≤ 1/2
  pos : 0 ≤ L
  inner : L ≤ (2-t)/3-κ-v+gap
theorem profiled_matrix :
    ∀ᶠ x : ℝ in atTop, ∀ (A : Band) (i : ℕ), A.b ≤ Uniform.edge → (marks A x i).Nonempty →
    ∀ v : ℝ, cutoff x i-κ/1000 ≤ v → v ≤ 1/2 → ∀ f : ArithmeticFunction ℝ,
    WellFactorable f (x^(Uniform.level A.a)) →
    ∃ (L : ℝ) (V U : Finset ℕ) (w g : ℕ → ℝ),
      Profile (wuTailBoxExponent x (2^i)) v L ∧
      (∀ d ∈ V, 0 < d ∧ (d : ℝ) ≤ x^(v-gap)) ∧ (∀ d ∈ U, 0 < d ∧ (d : ℝ) ≤ x^L) ∧
      (∀ d ∈ V, |w d| ≤ 1) ∧ (∀ d ∈ U, |g d| ≤ 1) ∧
      ∀ (T P : Finset ℕ) (α β : ℕ → ℝ),
        matrix (marks A x i) (residual A x) T P α β f =
        ∑ q ∈ V, ∑ d ∈ U, w q*g d*discrepancy T P α β (q*d) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < κ/1000 by norm_num [κ])).eventually_ge_atTop 2]
    with x hx htwo
  intro A i hEdge hQ v hv hv' f hf
  let t := wuTailBoxExponent x (2^i)
  let b := t+κ/1000
  let u := v-gap-b
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨q,hq⟩ := hQ
  have htb : t ≤ A.b := (mark_scale hx hq).2.2.2.2
  have hte : t ≤ Uniform.edge := htb.trans hEdge
  have ht : 1/3 ≤ t := (wuTailBoxExponent_mem x (2^i)).1
  have hb (q : ℕ) (hq : q ∈ marks A x i) : (q : ℝ) ≤ x^b := by
    dsimp only [b]
    rw [rpow_add hx₀,mul_comm]
    exact (mark_scale hx hq).2.2.2.1.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
  have hab : A.a ≤ b := by
    have hi := (mem_filter.mp hq).1
    rw [Uniform.box_interval hx A.hi,mem_filter,mem_Ioc,Nat.floor_lt
      (show 0 ≤ Uniform.bottom x A.a from le_max_of_le_left (rpow_nonneg hx₀.le _))] at hi
    exact (rpow_le_rpow_left_iff hx).mp
      (((le_max_left _ _).trans hi.1.1.le).trans (hb q hq))
  have hcut : cutoff x i = t+κ/50 := min_eq_right (by
    unfold Uniform.edge at hte
    unfold κ
    linarith only [hte])
  rw [hcut] at hv
  have hu : 0 ≤ u := by unfold u b gap slack; linarith only [hv,κ_pos]
  have hu' : u ≤ Uniform.level A.a := by
    have ha := A.lt.trans_le A.hi
    unfold u gap slack Uniform.level κ
    linarith only [hab,ha,hv']
  have hu'' : u < 1/3 := by unfold u b gap slack; linarith only [hv',ht,κ_pos]
  obtain ⟨V,U,w,g,hV,hU,hw,hg,he⟩ := factor_matrix hx hu hu' hu'' hb hf
  rw [show b+u = v-gap by unfold u; ring] at hV
  refine ⟨Uniform.level A.a-u,V,U,w,g,⟨ht,hte,?_,hv',sub_nonneg.mpr hu',?_⟩,hV,hU,hw,hg,he⟩
  · linarith only [hv]
  · change Uniform.level A.a-u ≤ (2-t)/3-κ-v+gap
    unfold u b Uniform.level κ
    linarith only [htb,A.narrow]
end H1Tail.Flow.PrimeBox.Two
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
def ChenRoughSplit (Q R Y : ℝ) (w : ArithmeticFunction ℝ) : Prop :=
  ∃ f g : ArithmeticFunction ℝ, BoundedOne f ∧ SupportedAt f Q ∧
    BoundedOne g ∧ SupportedAt g R ∧ ChenRough Y g ∧ w = f*g
end H1Tail
end
end
/- H1WuWideFold -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1Head.Pascadi H1AWu
def pad : ℝ := gap/2
theorem pad_range : 0 < pad ∧ pad < 1/8 := by norm_num [pad,gap,slack,κ]
def Rich (x d η : ℝ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) d, ChenRoughSplit (x^(u+pad)) (x^(d-u)) (x^η) f
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideFactor -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem sum_conv {f outer inner : ArithmeticFunction ℝ} {L Q₁ Q₂ : ℝ}
    (hf : SupportedAt f L) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hL : L ≤ Q₁*Q₂)
    (hOuterQ : SupportedAt outer Q₁) (hInnerQ : SupportedAt inner Q₂)
    (hFactor : f = outer*inner) :
    ∀ (mark : ℕ) (F : ℕ → ℝ),
        (∑ d ∈ Icc 1 ⌊L⌋₊, f d*F (mark*d)) =
          ∑ i ∈ Icc 1 ⌊Q₁⌋₊, ∑ j ∈ Icc 1 ⌊Q₂⌋₊, outer i*inner j*F ((mark*i)*j) := by
  intro mark F
  let L' := Q₁*Q₂
  have hQ : Q₁*Q₂ = L' := rfl
  have hlift : (∑ d ∈ Icc 1 ⌊L⌋₊, f d*F (mark*d)) = ∑ d ∈ Icc 1 ⌊L'⌋₊, f d*F (mark*d) := by
    apply sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono hL))
    intro d hd hnot
    have he : f d = 0 := by
      by_contra h
      exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,Nat.le_floor (hf d h)⟩)
    rw [he,zero_mul]
  rw [hlift]
  let S := Icc 1 ⌊Q₁⌋₊ ×ˢ Icc 1 ⌊Q₂⌋₊
  let D := Icc 1 ⌊L'⌋₊
  let prod (p : ℕ × ℕ) := p.1*p.2
  have hMap (p : ℕ × ℕ) (hp : p ∈ S) : prod p ∈ D := by
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hi₀ hj₀,Nat.le_floor (by
      change ((p.1*p.2 : ℕ) : ℝ) ≤ L'
      rw [Nat.cast_mul,← hQ]
      exact mul_le_mul ((Nat.cast_le.mpr hi₁).trans (Nat.floor_le (by linarith only [hQ₁])))
        ((Nat.cast_le.mpr hj₁).trans (Nat.floor_le (by linarith only [hQ₂])))
        (Nat.cast_nonneg _) (by linarith only [hQ₁]))⟩
  rw [hFactor]
  calc
    _ = ∑ d ∈ D, ∑ p ∈ d.divisorsAntidiagonal, outer p.1*inner p.2*F (mark*d) := by
      simp only [D,ArithmeticFunction.mul_apply,sum_mul]
    _ = ∑ d ∈ D, ∑ p ∈ S.filter (fun p => prod p = d), outer p.1*inner p.2*F (mark*prod p) := by
      apply sum_congr rfl
      intro d hd
      have hd₀ : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
      have hpSub : S.filter (fun p => prod p = d) ⊆ d.divisorsAntidiagonal := fun p hp =>
        Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hd₀⟩
      calc
        _ = ∑ p ∈ S.filter (fun p => prod p = d), outer p.1*inner p.2*F (mark*d) := by
          symm
          apply sum_subset hpSub
          intro p hp hOut
          obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          by_cases ho : outer p.1 = 0
          · simp [ho]
          by_cases hi : inner p.2 = 0
          · simp [hi]
          have hpos := mul_ne_zero_iff.mp (he.symm ▸ hd₀ : p.1*p.2 ≠ 0)
          exact (hOut (mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos.1,Nat.le_floor (hOuterQ _ ho)⟩,
              mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos.2,Nat.le_floor (hInnerQ _ hi)⟩⟩,he⟩)).elim
        _ = _ := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ S, outer p.1*inner p.2*F (mark*prod p) :=
      sum_fiberwise_of_maps_to hMap (fun p => outer p.1*inner p.2*F (mark*prod p))
    _ = _ := by simp only [S,sum_product,prod,Nat.mul_assoc]
theorem rich_matrix {x u b η : ℝ} (hx : 1 < x) {A : Band} {i : ℕ}
    (hu : 0 ≤ u) (hu' : u ≤ Uniform.level A.a) (hu'' : u+pad < 1/3)
    (hb : ∀ q ∈ marks A x i, (q : ℝ) ≤ x^b)
    {f : ArithmeticFunction ℝ} (hf : WellFactorable f (x^(Uniform.level A.a)))
    (hRich : Rich x (Uniform.level A.a) η f) :
    ∃ (V U : Finset ℕ) (w g : ℕ → ℝ),
      (∀ d ∈ V, 0 < d ∧ (d : ℝ) ≤ x^(b+(u+pad))) ∧
      (∀ d ∈ U, 0 < d ∧ (d : ℝ) ≤ x^(Uniform.level A.a-u)) ∧
      (∀ d ∈ V, |w d| ≤ 1) ∧ (∀ d ∈ U, |g d| ≤ 1) ∧
      (∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) ∧
      ∀ (T P : Finset ℕ) (α β : ℕ → ℝ),
        matrix (marks A x i) (residual A x) T P α β f =
        ∑ q ∈ V, ∑ d ∈ U, w q*g d*discrepancy T P α β (q*d) := by
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨a,g,ha,ha',hg,hg',hy,hConv⟩ := hRich u ⟨hu,hu'⟩
  have he := sum_conv hf.2.2.1
    (one_le_rpow hx.le (add_nonneg hu pad_range.1.le))
    (one_le_rpow hx.le (sub_nonneg.mpr hu'))
    (by rw [← rpow_add hx₀]; exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [pad_range.1]))
    ha' hg' hConv
  let Q := marks A x i
  let R := interval x (u+pad)
  refine ⟨moduli Q R,interval x (Uniform.level A.a-u),lifted Q R a,g,?_,
    (fun _ h => interval_bound hx₀ h),?_,(fun d _ => hg d),hy,?_⟩
  · intro d hd
    obtain ⟨⟨q,r⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨hq,hr⟩ := mem_product.mp h
    have hq₀ := (mark_scale hx hq).1.pos
    obtain ⟨hr₀,hr'⟩ := interval_bound hx₀ hr
    refine ⟨Nat.mul_pos hq₀ hr₀,?_⟩
    rw [Nat.cast_mul,rpow_add hx₀]
    exact mul_le_mul (hb q hq) hr' (Nat.cast_nonneg _) (by positivity)
  · intro d hd
    obtain ⟨⟨q,r⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨hq,hr⟩ := mem_product.mp h
    rw [lift_factor hx hu'' a hq hr]
    exact ha _
  intro T P α β
  rw [matrix,moduli,sum_image (injective hx hu'' A i),sum_product]
  apply sum_congr rfl
  intro q hq
  refine Eq.trans ?_ ((he q (discrepancy T P α β)).trans ?_)
  · rw [residual,sum_filter]
    apply sum_congr rfl
    intro d hd
    have hodd : Int.gcd (-2) (q*d : ℕ) = 1 ↔ d.Coprime 2 := by
      change (2 : ℕ).Coprime (q*d) ↔ d.Coprime 2
      rw [Nat.coprime_mul_iff_right,and_iff_right (mark_scale hx hq).2.1.symm,Nat.coprime_comm]
    unfold discrepancy
    simp only [hodd,mul_ite,mul_zero]
  · apply sum_congr rfl
    intro r hr
    rw [lift_factor hx hu'' a hq hr]
    rfl
theorem rich_profiled_matrix :
    ∀ᶠ x : ℝ in atTop, ∀ (A : Band) (i : ℕ), A.b ≤ Uniform.edge → (marks A x i).Nonempty →
    ∀ v : ℝ, cutoff x i-κ/1000 ≤ v → v ≤ 1/2 → ∀ (f : ArithmeticFunction ℝ) (η : ℝ),
    WellFactorable f (x^(Uniform.level A.a)) → Rich x (Uniform.level A.a) η f →
    ∃ (L : ℝ) (V U : Finset ℕ) (w g : ℕ → ℝ),
      Profile (wuTailBoxExponent x (2^i)) v L ∧
      (∀ d ∈ V, 0 < d ∧ (d : ℝ) ≤ x^(v-pad)) ∧ (∀ d ∈ U, 0 < d ∧ (d : ℝ) ≤ x^L) ∧
      (∀ d ∈ V, |w d| ≤ 1) ∧ (∀ d ∈ U, |g d| ≤ 1) ∧
      (∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) ∧
      ∀ (T P : Finset ℕ) (α β : ℕ → ℝ),
        matrix (marks A x i) (residual A x) T P α β f =
        ∑ q ∈ V, ∑ d ∈ U, w q*g d*discrepancy T P α β (q*d) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < κ/1000 by norm_num [κ])).eventually_ge_atTop 2]
    with x hx htwo
  intro A i hEdge hQ v hv hv' f η hf hRich
  let t := wuTailBoxExponent x (2^i)
  let b := t+κ/1000
  let u := v-gap-b
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨q,hq⟩ := hQ
  have htb : t ≤ A.b := (mark_scale hx hq).2.2.2.2
  have hte : t ≤ Uniform.edge := htb.trans hEdge
  have ht : 1/3 ≤ t := (wuTailBoxExponent_mem x (2^i)).1
  have hb (q : ℕ) (hq : q ∈ marks A x i) : (q : ℝ) ≤ x^b := by
    dsimp only [b]
    rw [rpow_add hx₀,mul_comm]
    exact (mark_scale hx hq).2.2.2.1.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
  have hab : A.a ≤ b := by
    have hi := (mem_filter.mp hq).1
    rw [Uniform.box_interval hx A.hi,mem_filter,mem_Ioc,Nat.floor_lt
      (show 0 ≤ Uniform.bottom x A.a from le_max_of_le_left (rpow_nonneg hx₀.le _))] at hi
    exact (rpow_le_rpow_left_iff hx).mp
      (((le_max_left _ _).trans hi.1.1.le).trans (hb q hq))
  have hcut : cutoff x i = t+κ/50 := min_eq_right (by
    unfold Uniform.edge at hte
    unfold κ
    linarith only [hte])
  rw [hcut] at hv
  have hu : 0 ≤ u := by unfold u b gap slack; linarith only [hv,κ_pos]
  have hu' : u ≤ Uniform.level A.a := by
    have ha := A.lt.trans_le A.hi
    unfold u gap slack Uniform.level κ
    linarith only [hab,ha,hv']
  have hu'' : u+pad < 1/3 := by unfold u b pad gap slack; linarith only [hv',ht,κ_pos]
  obtain ⟨V,U,w,g,hV,hU,hw,hg,hy,he⟩ := rich_matrix hx hu hu' hu'' hb hf hRich
  rw [show b+(u+pad) = v-pad by unfold u pad; ring] at hV
  refine ⟨Uniform.level A.a-u,V,U,w,g,⟨ht,hte,?_,hv',sub_nonneg.mpr hu',?_⟩,hV,hU,hw,hg,hy,he⟩
  · linarith only [hv]
  · change Uniform.level A.a-u ≤ (2-t)/3-κ-v+gap
    unfold u b Uniform.level κ
    linarith only [htb,A.narrow]
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII H1AWu H1Transfer TwinH2 H1ShellCounts
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

namespace TailBalancedProfile

private theorem singleton_discrepancy (q n : ℕ) :
    bilinearDiscrepancy {n} {1} (fun _ => 1) (fun _ => 1) (-2) q =
      hardHBPrimeDiscrepancy q n := by
  have he : Int.ModEq q (n:ℤ) (-2) ↔ q∣n+2 := by
    rw [Int.modEq_iff_dvd]
    constructor
    · intro h
      have h' : (q:ℤ)∣((n+2:ℕ):ℤ) := by
        simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_ofNat] using dvd_neg.mpr h
      exact_mod_cast h'
    · intro h
      have h' : (q:ℤ)∣((n+2:ℕ):ℤ) := by exact_mod_cast h
      apply dvd_neg.mp
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_ofNat] using h'
  simp only [bilinearDiscrepancy,sum_singleton,Nat.cast_one,mul_one,Nat.mul_one,he,hardHBPrimeDiscrepancy]
  split_ifs <;> simp

private theorem visible_profile {t v L : ℝ} (h : Profile t v L) :
    1/3≤t∧t≤2/5-1/100000000∧t+19*κ/1000≤v∧0≤L∧L≤(2-t)/3-κ-v+κ/500 := by
  refine ⟨h.lo,h.hi,h.short,h.pos,?_⟩
  convert h.inner using 1 <;> unfold gap slack <;> ring

private theorem visible_kernel (A : Band) (x : ℝ) (j : ℕ) (w : ArithmeticFunction ℝ)
    (V U : Finset ℕ) (f g : ℕ → ℝ)
    (hEq : ∀ T P : Finset ℕ, ∀ α β : ℕ → ℝ,
      matrix (marks A x j) (residual A x) T P α β w =
        ∑ q ∈ V, ∑ r ∈ U, f q*g r*discrepancy T P α β (q*r)) :
    ∀ n : ℕ, (∑ q ∈ marks A x j, ∑ r ∈ residual A x,
      w r*hardHBPrimeDiscrepancy (q*r) n) =
      ∑ q ∈ V, ∑ r ∈ U, f q*g r*
        (if Int.gcd (-2) (q*r:ℕ)=1 then hardHBPrimeDiscrepancy (q*r) n else 0) := by
  intro n
  simpa only [matrix,discrepancy,singleton_discrepancy] using
    hEq {n} {1} (fun _ => 1) (fun _ => 1)

private theorem printed_marks (A : Band) (x : ℝ) (j : ℕ) :
    marks A x j = (let a := A.a; let b := A.b; let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b);
      S.filter (fun q=>Nat.log 2 (q-1)=j)) := by
  ext q
  simp only [marks,Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,chenAngle,
    hardHBWuFirstDyadicIndex,one_mul,Finset.mem_filter,and_assoc]



theorem checkedA3 :
    let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀ j:ℕ,
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j);
  let R:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2);
  let κ:ℝ:=1/2000000;let d:=κ/500;
  (Q.Nonempty)→∀ v:ℝ,a'-κ/1000≤v→v≤1/2→
  ∃ (t L:ℝ)(V U:Finset ℕ)(f g:ℕ→ℝ),
  1/3≤t∧t≤2/5-1/100000000∧t+19*κ/1000≤v∧0≤L∧L≤(2-t)/3-κ-v+d∧
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-(if v≤1-(2-t)/3-d then d else d/2)))∧(∀ r∈U,0<r∧(r:ℝ)≤x^L)∧
  (∀ q∈V,|f q|≤1)∧(∀ r∈U,|g r|≤1)∧
  (¬(v≤1-(2-t)/3-d)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ)))∧
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K(k:ℕ):=∑ q∈Q,∑ r∈R,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
  (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0));
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ n,K n=K' n := by
  dsimp only
  intro a b ha hab he hn η hη
  let A : Band := ⟨a,b,ha,hab,he.trans (by norm_num),hn⟩
  filter_upwards [profiled_matrix,rich_profiled_matrix,eventually_gt_atTop (1:ℝ)] with x hp hp' hx
  try dsimp only
  intro w hw ho hSplit hRich j hQ v hv hv'
  have hl : 0 ≤ Uniform.level A.a := by
    dsimp only [Uniform.level,A]
    linarith only [hab,he]
  have hf : WellFactorable w (x^(Uniform.level A.a)) := by
    refine ⟨one_le_rpow hx.le hl,hw.1,hw.2,?_⟩
    intro Q R hQ hR hQR
    obtain ⟨f,g,hf,hg,hw⟩ := hSplit Q R hQ hR hQR
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,hw⟩
  have hr : Rich x (Uniform.level A.a) η w := by
    intro u hu
    obtain ⟨f,g,hf,hg,hRough,hew⟩ := hRich u hu.1 hu.2
    rw [show pad = (1:ℝ)/2000000000 by norm_num [pad,gap,slack,κ]]
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,hRough,hew⟩
  have hEdge : A.b ≤ Uniform.edge := he
  have hQ' : (marks A x j).Nonempty := by
    rw [printed_marks]
    exact hQ
  have hv₁ : cutoff x j-κ/1000 ≤ v := hv
  let t := wuTailBoxExponent x (2^j)
  have hGap : gap = (1:ℝ)/2000000/500 := by norm_num [gap,slack,κ]
  by_cases hWidth : v≤1-(2-t)/3-(1:ℝ)/2000000/500
  · obtain ⟨L,V,U,f,g,hP,hV,hU,hf,hg,hEq⟩ := hp A j hEdge hQ' v hv₁ hv' w hf
    obtain ⟨ht,ht',htv,hL,hLex⟩ := visible_profile hP
    refine ⟨t,L,V,U,f,g,ht,ht',htv,hL,hLex,?_,hU,hf,hg,(fun h => (h hWidth).elim),?_⟩
    · simpa only [if_pos hWidth,hGap] using hV
    · simpa only [printed_marks,Uniform.level,H1Tail.Flow.PrimeBox.residual,hardHBPrimeDiscrepancy,A] using
        visible_kernel A x j w V U f g hEq
  · obtain ⟨L,V,U,f,g,hP,hV,hU,hf,hg,hRough,hEq⟩ := hp' A j hEdge hQ' v hv₁ hv' w η hf hr
    obtain ⟨ht,ht',htv,hL,hLex⟩ := visible_profile hP
    refine ⟨t,L,V,U,f,g,ht,ht',htv,hL,hLex,?_,hU,hf,hg,(fun _ => hRough),?_⟩
    · simpa only [if_neg hWidth,pad,hGap] using hV
    · simpa only [printed_marks,Uniform.level,H1Tail.Flow.PrimeBox.residual,hardHBPrimeDiscrepancy,A] using
        visible_kernel A x j w V U f g hEq

end TailBalancedProfile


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

end StrictBalancedA3ProfileIsolated


theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.H3 := StrictBalancedA3ProfileIsolated.TailBalancedProfile.checkedA3
