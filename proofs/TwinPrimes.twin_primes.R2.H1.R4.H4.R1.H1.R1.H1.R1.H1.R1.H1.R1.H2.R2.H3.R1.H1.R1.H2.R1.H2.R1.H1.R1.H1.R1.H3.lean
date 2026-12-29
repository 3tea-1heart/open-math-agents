import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- The real-valued fixed cutoff. -/
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Dilation of the same fixed cutoff, not a newly chosen bump. -/
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- One explicit finite set containing every natural point of the cutoff support. -/
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

end UpperNative204
/-!
The weighted second-moment return.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

namespace TailBalancedInnerLibrary1
namespace H1AWu
end H1AWu
namespace H1LowTail
end H1LowTail
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset : tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_tsupport_subset
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset : ∀ {M : ℝ} (hM : 0 < M), tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_tsupport_subset
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_natSupport : ∀ {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0), m ∈ dyadicCutoffNatSupport M := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_mem_natSupport
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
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
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchDispersion -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenHarmonicCauchy {T : Finset ℕ} {Q : ℝ} (hQ : 1 ≤ Q)
    (hT : T ⊆ Icc 1 ⌊Q⌋₊) (f t : ℕ → ℝ) (hf : ∀ q ∈ T, |f q| ≤ 1) :
    (∑ q ∈ T, f q*t q)^2 ≤ (1+log Q)*∑ q ∈ T, (q:ℝ)*(t q)^2 := by
  have hid : (∑ q ∈ T, f q*t q) =
      ∑ q ∈ T, (f q/sqrt (q:ℝ))*(sqrt (q:ℝ)*t q) := by
    apply sum_congr rfl
    intro q hq
    have hp : (0:ℝ) < q := Nat.cast_pos.mpr (mem_Icc.mp (hT hq)).1
    rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne']
  have hleft : (∑ q ∈ T, (f q/sqrt (q:ℝ))^2) ≤ 1+log Q := by
    have hfloor : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
    have hfloor' : (0:ℝ) < ⌊Q⌋₊ := Nat.cast_pos.mpr hfloor
    calc
      _ ≤ ∑ q ∈ T, 1/(q:ℝ) := by
        apply sum_le_sum
        intro q hq
        rw [div_pow,sq_sqrt (Nat.cast_nonneg _),← sq_abs]
        exact div_le_div_of_nonneg_right
          ((pow_le_pow_left₀ (abs_nonneg _) (hf q hq) 2).trans_eq (one_pow _)) (Nat.cast_nonneg _)
      _ ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, 1/(q:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)
      _ ≤ 1+log (⌊Q⌋₊:ℝ) := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log _
      _ ≤ 1+log Q := add_le_add le_rfl (log_le_log hfloor' (Nat.floor_le (zero_le_one.trans hQ)))
  rw [hid]
  refine (sum_mul_sq_le_sq_mul_sq T (fun q => f q/sqrt (q:ℝ)) (fun q => sqrt (q:ℝ)*t q)).trans ?_
  simp only [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right hleft (sum_nonneg (fun _ _ => by positivity))
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRowMass -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
def chenOuter (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime 2 q)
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
def plainSum (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) : ℝ :=
  ∑ m ∈ T, ∑ n ∈ P, α m*β n*(∑ q ∈ V, ∑ r ∈ U, w q*g r*plain q r n (m*n))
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
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSquare -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def row (B S : Finset ℕ) (v g : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ n ∈ B, ∑ r ∈ S, v n*g r*plain q r n (m*n)
def energy (B S : Finset ℕ) (v g : ℕ → ℝ) (M Q : ℝ) : ℝ :=
  ∑ q ∈ chenOuter Q, (q:ℝ)*∑ m ∈ dyadicCutoffNatSupport M,
    scaledDyadicCutoff M m*(row B S v g q m)^2
theorem row_eq (V S T B : Finset ℕ) (w g u v : ℕ → ℝ) :
    plainSum V S T B w g u v =
      ∑ q ∈ V, w q*∑ m ∈ T, u m*row B S v g q m := by
  unfold plainSum row
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring
theorem first_square {M Q W : ℝ} (hM : 0 < M) (hQ : 1 ≤ Q)
    {V S T B : Finset ℕ} (hV : V ⊆ chenOuter Q)
    (hT : ∀ m ∈ T, (m:ℝ) ∈ Set.Icc M (2*M))
    {u w : ℕ → ℝ} (hu : ∀ m ∈ T, |u m| ≤ W) (hw : ∀ q ∈ V, |w q| ≤ 1)
    (g v : ℕ → ℝ) :
    |plainSum V S T B w g u v|^2 ≤
      (1+log Q)*((T.card:ℝ)*W^2*energy B S v g M Q) := by
  have hV' : V ⊆ Icc 1 ⌊Q⌋₊ := fun _ h => (mem_filter.mp (hV h)).1
  have hu' : (∑ m ∈ T, (u m)^2) ≤ (T.card:ℝ)*W^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun m hm => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu m hm) 2
  have hs : T ⊆ dyadicCutoffNatSupport M := fun m hm =>
    scaledDyadicCutoff_mem_natSupport hM m (by rw [scaledDyadicCutoff_eq_one hM (hT m hm)]; norm_num)
  rw [sq_abs,row_eq]
  refine (chenHarmonicCauchy hQ hV' w _ hw).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one (log_nonneg hQ))
  unfold energy
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ =>
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg
      (fun _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _) (sq_nonneg _))))))
  apply sum_le_sum
  intro q hq
  rw [mul_left_comm ((T.card:ℝ)*W^2)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (sum_mul_sq_le_sq_mul_sq T u (row B S v g q)).trans
    (mul_le_mul hu' ?_ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _) (sq_nonneg _)))
  exact sum_le_sum (fun m hm => by rw [scaledDyadicCutoff_eq_one hM (hT m hm),one_mul])
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem log_outer {x Q : ℝ} (_hx : 1 < x) (hl : 1 ≤ log x)
    (hq : 1 ≤ Q) (hqx : Q ≤ x) : 1+log Q ≤ 2*log x := by
  linarith only [log_le_log (zero_lt_one.trans_le hq) hqx, hl]
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def windowDepth (N : ℕ) := 2*N+145
theorem plain_scale {W : ℝ} (hW : 0 < W) (V S T B : Finset ℕ) (w g α β : ℕ → ℝ) :
    plainSum V S T B w g α β = W * plainSum V S T B w g α (fun n => β n/W) := by
  unfold plainSum
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  field_simp
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu H1Transfer
end
end
open Filter Finset Real TailBalancedInnerLibrary1.H1LowTail TailBalancedInnerLibrary1.H1Tail TailBalancedInnerLibrary1.H1Tail.TypeIII
open TailBalancedInnerLibrary1.H1Tail.Flow.PrimeBox TailBalancedInnerLibrary1.H1Tail.Flow.PrimeBox.Two
open TailBalancedInnerLibrary1.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TailBalancedInnerProof
private theorem printed_odd_sum (V U T B : Finset ℕ) (w g α β : ℕ → ℝ) :
    plainSum (oddPart V) (oddPart U) T B w g α β =
      ∑ m∈T,∑ n∈B,α m*β n*(∑ q∈V,∑ r∈U,w q*g r*
        (if Int.gcd (-2) (q*r:ℕ)=1 then plain q r n (m*n) else 0)) := by
  unfold plainSum oddPart
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => congrArg (α m*β n*·) ?_
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  have hOdd (r : ℕ) : Int.gcd (-2) ((q*r:ℕ):ℤ)=1 ↔ (2:ℕ).Coprime q ∧ (2:ℕ).Coprime r :=
    Nat.coprime_mul_iff_right
  by_cases hq : (2:ℕ).Coprime q
  · rw [if_pos hq,sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : (2:ℕ).Coprime r
    · rw [if_pos hr,if_pos ((hOdd r).mpr ⟨hq,hr⟩)]
    · rw [if_neg hr,if_neg (fun h => hr ((hOdd r).mp h).2),mul_zero]
  · rw [if_neg hq]
    symm
    exact sum_eq_zero fun r _ => by rw [if_neg (fun h => hq ((hOdd r).mp h).1),mul_zero]

private theorem printed_row (U B : Finset ℕ) (h g : ℕ → ℝ) (q m : ℕ) :
    row B (oddPart U) h g q m =
      ∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then plain q r n (m*n) else 0) := by
  unfold row oddPart
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have hOdd : (2:ℕ).Coprime r ↔ r.Coprime 2 := Nat.coprime_comm
  by_cases hr : r.Coprime 2
  · simp only [if_pos hr,if_pos (hOdd.mpr hr)]
  · simp only [if_neg hr,if_neg (fun h => hr (hOdd.mp h)),mul_zero]

private theorem printed_outer (Q : ℝ) :
    chenOuter Q = (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => q.Coprime 2) := by
  unfold chenOuter
  exact filter_congr fun q _ => Nat.coprime_comm



theorem checkedA3 :
  ∀ N:ℕ,∃ D>0,∀ᶠ x:ℝ in atTop,∀ v:ℝ,1/3≤v→v≤1/2→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ)(C:ℝ),0≤C→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  (∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^(2*N+145:ℕ))→
  let W:ℝ:=((1+log (2*x))*(log x)^2)^12;
  ∀ (V T B:Finset ℕ)(w α β:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤Q)→(∀ q∈V,|w q|≤1)→
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→B⊆J→
  (∀ m∈T,|α m|≤W)→(∀ n∈B,|β n|≤W)→
  |∑ m∈T,∑ n∈B,α m*β n*(∑ q∈V,∑ r∈U,w q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n (m*n) else 0))|≤D*sqrt (C+1)*x/(log x)^N := by
  intro N
  refine ⟨Real.sqrt (4*3^48),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1] with x hx hl
  dsimp only
  intro v hv₀ hv U g C hC hEnergy V T B w α β hV hw hT hB hα hβ
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  let M := x^(1-v)
  let Q := x^(v-(1/2000000000:ℝ))
  let Z := 3^12*(log x)^36
  have hZ : 0<Z := by unfold Z; positivity
  have hM : 0<M := by unfold M; positivity
  have hQ : 1≤Q := one_le_rpow hx₁.le (by linarith only [hv₀])
  have hQx : Q≤x := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hx₁.le (show v-(1/2000000000:ℝ)≤1 by linarith only [hv])
  let V₁ := oddPart V
  have hV₁ (q : ℕ) (hq : q∈V₁) : q∈V := (mem_filter.mp hq).1
  have hSub : V₁⊆chenOuter Q := by
    intro q hq
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hV q (hV₁ q hq)).1, Nat.le_floor (hV q (hV₁ q hq)).2⟩,?_⟩
    exact (mem_filter.mp hq).2
  have hW := fullLevelHBWeight_le_logPower hx₁ hl.le
  have hα' (m : ℕ) (hm : m∈T) : |α m|≤Z := (hα m hm).trans hW
  let β₁ (n : ℕ) := β n/Z
  have hβ' (n : ℕ) (hn : n∈B) : |β₁ n|≤1 := by
    simpa only [β₁,abs_div,abs_of_pos hZ,div_le_one hZ] using (hβ n hn).trans hW
  have h := hEnergy B β₁ hB hβ'
  have he : energy B (oddPart U) β₁ g M Q ≤ C*(x*x^v)/(log x)^(windowDepth N) := by
    simpa only [energy,printed_outer,printed_row,dyadicCutoffNatSupport,scaledDyadicCutoff,
      dyadicCutoff,dyadicBump,plain,hit,one_div,M,Q,windowDepth,mul_assoc] using h
  have hCard : (T.card:ℝ)≤2*M := card_scale (by positivity) fun m hm =>
    ⟨Nat.cast_pos.mp (hM.trans_le (hT m hm).1),(hT m hm).2⟩
  have hLog := log_outer hx₁ hl.le hQ hQx
  have hL : 0≤1+log Q := add_nonneg zero_le_one (log_nonneg hQ)
  have hs := first_square (S := oddPart U) (B := B) hM hQ hSub hT hα' (fun q hq => hw q (hV₁ q hq)) g β₁
  have hProd : M*x^v=x := by
    unfold M
    rw [← rpow_add hx₀,sub_add_cancel,rpow_one]
  have hM' : M = x/x^v := (eq_div_iff (by positivity)).mpr hProd
  have hEstimate : |plainSum V₁ (oddPart U) T B w g α β| ≤ Real.sqrt (4*3^48)*Real.sqrt (C+1)*x/(log x)^N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [plain_scale hZ V₁ (oddPart U) T B w g α β,abs_mul,abs_of_pos hZ,mul_pow]
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg Z)).trans ?_
    calc
      _ ≤ Z^2*((1+log Q)*((T.card:ℝ)*Z^2*(C*(x*x^v)/(log x)^(windowDepth N)))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (by positivity)) hL) (sq_nonneg _)
      _ ≤ Z^2*((2*log x)*(2*M*Z^2*((C+1)*(x*x^v)/(log x)^(windowDepth N)))) := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ = _ := by
        rw [div_pow,mul_pow (_*_),mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        unfold Z windowDepth
        rw [pow_add (log x) (2*N) 145,Nat.mul_comm 2 N,pow_mul (log x) N 2,hM']
        field_simp <;> ring
  rw [printed_odd_sum] at hEstimate
  simpa only [V₁,plain,hit,one_div] using hEstimate

end TailBalancedInnerProof
end TailBalancedInnerLibrary1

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

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := TailBalancedInnerLibrary1.TailBalancedInnerProof.checkedA3
