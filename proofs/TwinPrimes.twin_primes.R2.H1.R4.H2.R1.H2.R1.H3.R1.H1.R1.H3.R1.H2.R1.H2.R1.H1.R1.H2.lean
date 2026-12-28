import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
Verify the short-period, divisor and elementary price bounds.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Head.Pascadi.LevelTrace
end H1Head.Pascadi.LevelTrace
namespace H1Head.Pascadi.W5.Third.Scale
end H1Head.Pascadi.W5.Third.Scale
namespace H1Head.Pascadi.WattReturn
end H1Head.Pascadi.WattReturn
namespace H1Head.Pascadi.WattSeedInput.Iteration
end H1Head.Pascadi.WattSeedInput.Iteration
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace H1Tail
end H1Tail
namespace H1Tail.Flow.PrimeBox.Two.Double
end H1Tail.Flow.PrimeBox.Two.Double
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
/- H1APascadiW6 -/
section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
abbrev W6Index := (ℕ × ℕ) × (ℤ × ℤ) × ℤ
def w6IndexFrequency (i : W6Index) : ℤ :=
  i.2.1.1 * (i.1.1 : ℤ) - i.2.1.2 * (i.1.2 : ℤ)
def w6OuterSupport (a : ℤ) (S : Finset ℕ) (H F : Finset ℤ) : Finset W6Index :=
  ((S ×ˢ S) ×ˢ ((H ×ˢ H) ×ˢ F)).filter fun i =>
    (i.1.1*i.1.2).Coprime a.natAbs ∧ w6IndexFrequency i ≠ 0
end
end H1Head.Pascadi
end
/- H1ADivisorEnvelope -/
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
/- H1S1ComplementaryDyadic -/
section
open Finset Real
namespace H1.ShortC2
noncomputable section
theorem one_add_log_le_power {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    1+log x ≤ (1+η⁻¹)*x^η := by
  rw [add_mul,one_mul,← div_eq_inv_mul]
  exact add_le_add (one_le_rpow hx hη.le) (log_le_rpow_div (zero_le_one.trans hx) hη)
end
end H1.ShortC2
end
/- H1S1RealRadialTest -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
structure RealRadialTest (a : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ 1 toFun
  zero_below : ∀ u < a, toFun u = 0
  zero_above : ∃ b, ∀ u > b, toFun u = 0
end
end H1.ShortC2
end
/- H1S1LogRadialTests -/
section
open Filter Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private def unitLogWindow (x : ℝ) : ℝ := smoothTransition x * smoothTransition (1-x)
private theorem unitLogWindow_smooth : ContDiff ℝ ∞ unitLogWindow :=
  smoothTransition.contDiff.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
private def unitLogWindowMass : ℝ := ∫ x in (0:ℝ)..1, unitLogWindow x
def normalizedLogWindow (L δ x : ℝ) : ℝ := unitLogWindow ((x-L)/δ)/(unitLogWindowMass*δ)
theorem normalizedLogWindow_smooth (L δ : ℝ) : ContDiff ℝ ∞ (normalizedLogWindow L δ) :=
  (unitLogWindow_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
theorem normalizedLogWindow_support {L δ : ℝ} (hδ : 0 < δ) :
    support (normalizedLogWindow L δ) ⊆ Ioo L (L+δ) := by
  intro x hx
  apply mem_Ioo.mpr
  change normalizedLogWindow L δ x ≠ 0 at hx
  constructor
  · by_contra! he
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hδ.le)])
  · by_contra! he
    have ht : 1 ≤ (x-L)/δ := (le_div_iff₀ hδ).2 (by linarith)
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)])
end
end H1Spectrum
end
/- H1S1SwapCutoffs -/
section
open Function MeasureTheory Real Set H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swapAbelRatio (w : ℝ) : ℝ := w*normalizedLogWindow 2 1 w
private theorem swapAbelRatio_window_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : normalizedLogWindow 2 1 w = 0 := by
  apply notMem_support.mp
  intro hn
  have h := normalizedLogWindow_support (L := 2) zero_lt_one hn
  exact hw ⟨h.1.le,by simpa only [show (2:ℝ)+1 = 3 by norm_num] using h.2.le⟩
theorem swapAbelRatio_smooth : ContDiff ℝ ∞ swapAbelRatio := contDiff_id.mul (normalizedLogWindow_smooth 2 1)
theorem swapAbelRatio_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : swapAbelRatio w = 0 := by
  simp only [swapAbelRatio,swapAbelRatio_window_zero hw,mul_zero]
end
end H1.ShortC2
end
/- H1S1SwappedSliceSupport -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swappedSliceReference : RealRadialTest (1/4096:ℝ) :=
  ⟨swapAbelRatio,swapAbelRatio_smooth.of_le (by simp),fun u hu => swapAbelRatio_zero (fun h => by linarith only [hu,h.1]),
    ⟨3,fun u hu => swapAbelRatio_zero (fun h => hu.not_ge h.2)⟩⟩
end
end H1.ShortC2
end
/- H1FrontWattProductMass -/
section
section
open Finset MeasureTheory Real H1Spectrum H1.ShortC2
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
def wattReferenceDiagonal : ℝ :=
  ‖∫ u in Set.Ioi (0:ℝ), ((swappedSliceReference.toFun u*swappedSliceReference.toFun u/u^2:ℝ):ℂ)‖
end
end H1Head.Pascadi
end
end
/- H1FrontWattCanonicalSeed -/
section
open Finset Real H1.ShortC2 H1Spectrum
open scoped ComplexConjugate ContDiff
namespace H1Head.Pascadi
noncomputable section
def wattRadialRatio (A B t s : ℝ) :=
  2*sqrt (64*4096*(B*s)/(A*t))*4096*(B*s)
end
end H1Head.Pascadi
open Real
end
/- H1AddThinSeedReturn -/
section
section
noncomputable section
open Finset Real H1.ShortC2 H1Spectrum
open scoped ComplexConjugate ContDiff InnerProductSpace
namespace H1Head.Pascadi.WattSeedInput.Iteration
variable {P V J T R D L : ℝ} {j : ℕ} {I : Finset ℤ} {α : ℤ → ℂ}
def factor : ℝ := max 2 (2*(2*sqrt (2*64/(1/4096:ℝ))/(1/4096)))
theorem factor_ge : 2 ≤ factor := le_max_left _ _
end H1Head.Pascadi.WattSeedInput.Iteration
end
end
end
/- H1AddThinWattReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
def det (a : ℤ) (p : W6Index) := a*w6IndexFrequency p
end H1Head.Pascadi.WattReturn
end
end
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology
namespace H1Head.Pascadi.WattReturn
open WattSeedInput.Iteration
structure Marks where
  S : Finset ℕ
  H : Finset ℤ
  L : ℕ
  U : ℕ
  lower : ℤ
  width : ℕ
def Marks.rows (m : Marks) (a : ℤ) := w6OuterSupport a m.S m.H {0}
end H1Head.Pascadi.WattReturn
end
end
end
/- H1AddThinReferenceReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.Additive
variable {r : ℕ} [NeZero r] {s : ℕ} {A B : ℤ} {I J : ℕ}
  {H : Finset ℤ} {w : ℤ × ℤ → ℂ} {F : ℤ → ℤ → ℂ}
def axis (A : ℤ) (I : ℕ) := Ico A (A+I)
end H1Head.Pascadi.Additive
end
end
end
/- H1AddThinSmoothReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def indices (n R : ℕ) := Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)
theorem indices_iff {n R : ℕ} {k : ℤ} : k ∈ indices n R ↔ k.natAbs ≤ n*R := by
  rw [indices,mem_Icc]
  omega
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
variable {c : ℕ} [NeZero c] {T : Finset ℤ} {R : ℕ}
def Within (c R : ℕ) (T : Finset ℤ) := ∀ b ∈ T, 8*π*R*|(b:ℝ)| ≤ c
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinFourthReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def elementary (S : Finset ℕ) (H F : Finset ℤ) (Q : Finset ℕ) (L U M : ℕ) (B : ℝ) :=
  B*((S.card:ℝ)*H.card*M*F.card*Q.card + (S.card:ℝ)^2*H.card^2*F.card*((U:ℝ)/L*M))
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinUniformReturn -/
section
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def low (C : ℝ) := ⌈C/2⌉₊
def top (C : ℝ) := ⌊4*C⌋₊
def mods (C : ℝ) := Icc (low C) (top C)
def band (W : ℝ) : Finset ℤ :=
  (indices 1 ⌊5/4*W⌋₊).filter fun f => W ≤ (f.natAbs:ℝ)
theorem low_pos {C : ℝ} (hc : 0 < C) : 0 < low C := Nat.ceil_pos.mpr (by positivity)
theorem mem_mods {C : ℝ} (hc : 0 < C) (c : ℕ) :
    c ∈ mods C ↔ (c:ℝ)/C ∈ Set.Icc (1/2:ℝ) 4 := by
  rw [mods,mem_Icc,low,top,Nat.ceil_le,Nat.le_floor_iff (by positivity),Set.mem_Icc,
    le_div_iff₀ hc,div_le_iff₀ hc,one_div,inv_mul_eq_div]
theorem mem_band {W : ℝ} (hw : 0 < W) (f : ℤ) :
    f ∈ band W ↔ (f.natAbs:ℝ) ∈ Set.Icc W (5/4*W) := by
  rw [band,mem_filter,indices_iff,one_mul,Nat.le_floor_iff (by positivity),Set.mem_Icc,and_comm]
theorem band_ne {W : ℝ} (hw : 0 < W) {f : ℤ} (hf : f ∈ band W) : f ≠ 0 := by
  have he := hw.trans_le ((mem_band hw f).mp hf).1
  rintro rfl
  norm_num at he
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
def period (r : ℕ) (B : ℝ) := 64*((r:ℝ)+1)*B
def depth (r : ℕ) (B C : ℝ) := ⌊C/period r B⌋₊
theorem period_pos (r : ℕ) {B : ℝ} (hb : 0 < B) : 0 < period r B := by
  unfold period
  positivity
theorem depth_pair (r : ℕ) {B C : ℝ} (hb : 0 < B) (hc : period r B ≤ C) :
    0 < depth r B C ∧ (depth r B C:ℝ)*period r B ≤ C ∧ C/(depth r B C) ≤ 2*period r B := by
  have hp := period_pos r hb
  have h₁ : 1 ≤ C/period r B := (one_le_div hp).mpr hc
  have h₂ : 1 ≤ depth r B C := Nat.le_floor (by simpa using h₁)
  have h₃ : (1:ℝ) ≤ depth r B C := by exact_mod_cast h₂
  have h₄ : C/period r B < (depth r B C:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨h₂,(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),?_⟩
  rw [div_le_iff₀ (zero_lt_one.trans_le h₃),mul_right_comm]
  exact (div_le_iff₀ hp).mp (by linarith only [h₄,h₃])
theorem short_within {r : ℕ} {B C : ℝ} (hb : 0 < B) (hc : period r B ≤ C)
    {T : Finset ℤ} (ht : ∀ b ∈ T, |(b:ℝ)| ≤ B) (c : ℕ) (h : c ∈ mods C) :
    Within c (depth r B C) T := by
  have hc' := (period_pos r hb).trans_le hc
  have hh := ((mem_mods hc' c).mp h).1
  have h₀ := (depth_pair r hb hc).2.1
  have h₁ : 8*π*B ≤ period r B/2 := by
    unfold period
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hb.le]
  intro b h
  calc
    _ ≤ 8*π*depth r B C*B := mul_le_mul_of_nonneg_left (ht _ h) (by positivity)
    _ = (depth r B C:ℝ)*(8*π*B) := by ring
    _ ≤ (depth r B C:ℝ)*(period r B/2) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ c := by linarith only [h₀,(le_div_iff₀ hc').mp hh]
theorem short_clear {r : ℕ} {B C W : ℝ} (hb : 0 < B) (hc : period r B ≤ C)
    (hw : 0 < W) (hwb : W ≤ B) (f : ℤ) (hf : f ∈ band W) :
    f.natAbs*((r+1)*depth r B C) < low C := by
  have h₁ := (mem_band hw _).mp hf
  have hc' := (period_pos r hb).trans_le hc
  have h₀ := (depth_pair r hb hc).2.1
  have hl : C/2 ≤ (low C:ℝ) := Nat.le_ceil _
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ 5/4*B*(((r:ℝ)+1)*depth r B C) :=
      mul_le_mul_of_nonneg_right (by linarith only [h₁.2,hwb]) (by positivity)
    _ < C/2 := by unfold period at h₀; linarith only [h₀,hc']
    _ ≤ _ := hl
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
theorem band_card {W : ℝ} (hw : 0 < W) : ((band W).card:ℝ) ≤ 4*W := by
  have hh : (band W).card ≤ ((Icc 1 ⌊5/4*W⌋₊) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun f : ℤ => (f.natAbs,decide (0 < f)))
    · intro f h
      have hf := (mem_band hw f).mp h
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr (band_ne hw h),
        Nat.le_floor hf.2⟩,mem_univ _⟩
    · intro i _ j _ he
      have h₁ : i.natAbs = j.natAbs := congrArg Prod.fst he
      have h₂ : decide (0 < i) = decide (0 < j) := congrArg Prod.snd he
      simp only [decide_eq_decide] at h₂
      omega
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_bool] at hh
  have hu : ((band W).card:ℝ) ≤ (⌊5/4*W⌋₊:ℝ)*2 := by exact_mod_cast hh
  linarith only [hu,Nat.floor_le (show 0 ≤ 5/4*W by positivity),hw]
theorem mods_card {C : ℝ} (hc : 0 < C) : ((mods C).card:ℝ) ≤ 4*C := by
  have hl := low_pos hc
  have h : (mods C).card ≤ top C := by
    rw [mods,Nat.card_Icc]
    omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
theorem ratio_bound {C : ℝ} (hc : 0 < C) : (top C:ℝ)/low C ≤ 8 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (low_pos hc))]
  have hu : (top C:ℝ) ≤ 4*C := Nat.floor_le (by positivity)
  have hl : C/2 ≤ (low C:ℝ) := Nat.le_ceil _
  linarith only [hu,hl]
def mainFee (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) (C W : ℝ) :=
  32*W*((S.card:ℝ)*H.card*M*C + (S.card:ℝ)^2*H.card^2*M)
theorem mainFee_pos (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {C W : ℝ}
    (hc : 0 < C) (hw : 0 < W) : 0 ≤ mainFee S H M C W := by
  unfold mainFee
  positivity
theorem elementary_le (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {B C W : ℝ}
    (hb : 0 ≤ B) (hc : 0 < C) (hw : 0 < W) :
    elementary S H (band W) (mods C) (low C) (top C) M B ≤ B*mainFee S H M C W := by
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mainFee,mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (S.card:ℝ)*H.card*M*(4*W)*(4*C) := by gcongr <;> first | exact band_card hw | exact mods_card hc
      _ ≤ _ := by
        ring_nf
        gcongr
        norm_num
  · calc
      _ ≤ (S.card:ℝ)^2*H.card^2*(4*W)*(8*M) := by gcongr <;> first | exact band_card hw | exact ratio_bound hc
      _ = _ := by ring
end H1Head.Pascadi.W5
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive
theorem short_fee (S : Finset ℕ) (H : Finset ℤ) (M : ℕ) {B C W : ℝ}
    (hb : 0 < B) (hc : 0 < C) (hw : 0 < W) {r : ℕ} (hl : period r B ≤ C) :
    elementary S H (band W) (mods C) (low C) (top C) M (C/depth r B C) ≤
      2*period r B * mainFee S H M C W :=
  (elementary_le S H M (by positivity) hc hw).trans (mul_le_mul_of_nonneg_right
    (depth_pair r hb hl).2.2 (mainFee_pos S H M hc hw))
end H1Head.Pascadi.W5
end
end
end
/- H1AddThinCapacityReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5
open H1Head.Pascadi.Additive WattReturn WattSeedInput.Iteration
open H1Head.BFI
namespace AllBands
open H1Head.Pascadi.LevelTrace
def rho : ℝ := wattRadialRatio (5/4) (8/5) (4/5) (5/4)
variable {R N X Z C P₀ L T G D j W K P : ℝ} {k l n : ℕ}
structure Reserve (L E X T G : ℝ) (k l n : ℕ) : Prop where
  large : (2:ℝ)^40 ≤ E
  radial : rho ≤ E
  dilation : factor*factor^n ≤ E
  expansion : factor^n*G ≤ E
  depth : 1 ≤ T
  tiny : T ≤ E
  growth : 1 ≤ G
  level : 2*(factor^n*G) ≤ L^2
  reach : 2*L^2 ≤ 16*G^n
  scale : T ≤ X
  cap : 32*L^2 ≤ X
  support : rho*(L^2)^2 ≤ X
  transfer : 4*(16*L^2*G^n)^2 ≤ X
  tail : X^6 ≤ T^k
  moment : X ≤ (T^2)^l
end AllBands
end H1Head.Pascadi.W5
end
end
/- H1AddThirdReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
structure Dyad (J : Finset ℕ) (X : ℝ) : Prop where
  size : 1 ≤ X
  lower : ∀ n ∈ J, X ≤ n
  upper : ∀ n ∈ J, (n:ℝ) ≤ 2*X
  count : (J.card:ℝ) ≤ X
namespace Dyad
variable {J : Finset ℕ} {X : ℝ} {n : ℕ}
theorem pos (h : Dyad J X) : 0 < X := zero_lt_one.trans_le h.size
theorem active (h : Dyad J X) (hn : n ∈ J) : 0 < n :=
  Nat.cast_pos.mp (h.pos.trans_le (h.lower n hn))
end Dyad
end H1Head.Pascadi.W5.Third
end
end
/- H1AddScalePriceReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Shape where
  S : Finset ℕ
  L : ℕ
  A : ℤ
  I : ℕ
  large : 8 ≤ L
  dyad : Dyad S L
  height : 1 ≤ I
  origin : -(I:ℤ) ≤ A
  start : A ≤ 0
namespace Shape
variable (s : Shape)
def marks : WattReturn.Marks :=
  ⟨s.S,Additive.axis s.A s.I,s.L,2*s.L,s.A,s.I⟩
theorem lpos : (0:ℝ) < s.L := s.dyad.pos
theorem ipos : (0:ℝ) < s.I := by exact_mod_cast s.height
theorem axis_count : s.marks.H.card = s.I := by
  simp [marks,Additive.axis,Int.card_Ico]
theorem interval {i : ℤ} (hi : i ∈ s.marks.H) :
    s.A ≤ i ∧ i < s.A+s.I := mem_Ico.mp hi
theorem magnitude {i : ℤ} (hi : i ∈ s.marks.H) : i.natAbs ≤ s.I := by
  have ha := s.origin
  have hb := s.start
  obtain ⟨hu,hv⟩ := s.interval hi
  omega
def length := 8*(s.L:ℝ)*s.I
theorem product_bound {i : ℤ} {t : ℕ} (hi : i ∈ s.marks.H) (ht : t ∈ s.S) :
    (i.natAbs:ℝ)*t ≤ 2*s.L*s.I :=
  (mul_le_mul (Nat.cast_le.mpr (s.magnitude hi)) (s.dyad.upper _ ht)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
theorem freq_bound {a : ℤ} (ha : a.natAbs = 2) (y : W6Index)
    (hy : y ∈ w6OuterSupport a s.S s.marks.H {0}) :
    ((a*w6IndexFrequency y).natAbs:ℝ) ≤ s.length := by
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  simp only [mem_product] at hy
  rw [Int.natAbs_mul,Nat.cast_mul,ha,Nat.cast_ofNat,w6IndexFrequency]
  have hu := Nat.cast_le (α := ℝ) |>.mpr
    (Int.natAbs_sub_le (y.2.1.1*(y.1.1:ℤ)) (y.2.1.2*(y.1.2:ℤ)))
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_add,Nat.cast_mul] at hu
  unfold length
  linarith only [hu,s.product_bound hy.2.1.1 hy.1.1,s.product_bound hy.2.1.2 hy.1.2]
end Shape
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Window (L I B C W : ℝ) : Prop where
  mark : 8 ≤ L
  height : 1 ≤ I
  base : 16 ≤ B
  low : B*L ≤ 4*C
  high : C ≤ 2*B*L
  start : 1 ≤ W
  span : I*W ≤ L
namespace Window
variable {L I B C W : ℝ}
theorem lpos (h : Window L I B C W) : 0 < L := by linarith only [h.mark]
theorem ipos (h : Window L I B C W) : 0 < I := zero_lt_one.trans_le h.height
theorem bpos (h : Window L I B C W) : 0 < B := by linarith only [h.base]
theorem wpos (h : Window L I B C W) : 0 < W := zero_lt_one.trans_le h.start
end Window
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
namespace Shape
variable {s : Shape} {E X g B C W : ℝ} {θ H : ℝ} {a : ℤ}
structure Control (s : Shape) (E X : ℝ) : Prop where
  size : 1 ≤ E
  large : 4*(s.L:ℝ)^2 ≤ X
  reach : 2*s.length ≤ X
  cut : (8388608*((s.I:ℝ)*(2*s.length)))^2 ≤ X
  logarithm : 1+log X ≤ E
  divisors : ∀ n : ℕ, (n:ℝ) ≤ X → (n.divisors.card:ℝ) ≤ E
end Shape
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Overhead (E : ℝ) : Prop where
  large : (2:ℝ)^40 ≤ E
  diagonal : wattReferenceDiagonal ≤ E
namespace Overhead
variable {E : ℝ}
theorem one (h : Overhead E) : 1 ≤ E := by linarith only [h.large]
theorem pos (h : Overhead E) : 0 < E := zero_lt_one.trans_le h.one
end Overhead
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
structure Balance (L I B W g V : ℝ) : Prop where
  extra : 1 ≤ g
  pos : 0 < V
  saving : V ≤ 1
  diagonal : I*W ≤ V*L
  spectral : I^2*(L*W)*g ≤ (B*V)^2
namespace Balance
variable {L I B C W g V : ℝ}
theorem basic (a : Balance L I B W g V) (w : Window L I B C W) : I^2*(L*W) ≤ (B*V)^2 :=
  (le_mul_of_one_le_right (mul_nonneg (sq_nonneg I) (mul_pos w.lpos w.wpos).le) a.extra).trans
    a.spectral
theorem smaller (a : Balance L I B W g V) (w : Window L I B C W) : I^2*W ≤ B^2 := by
  have hl : 1 ≤ L := by linarith only [w.mark]
  have hw := w.wpos
  have hb := w.bpos
  calc
    _ ≤ I^2*(L*W) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw.le hl) (sq_nonneg _)
    _ ≤ (B*V)^2 := a.basic w
    _ ≤ _ := pow_le_pow_left₀ (mul_pos hb a.pos).le (mul_le_of_le_one_right hb.le a.saving) 2
end Balance
end H1Head.Pascadi.W5.Third.Scale
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
variable {L I B C W g V E : ℝ}
theorem Balance.height_base (a : Balance L I B W g V) (w : Window L I B C W) : I ≤ B := by
  have hh := (le_mul_of_one_le_right (sq_nonneg I) w.start).trans (a.smaller w)
  nlinarith only [hh,w.ipos,w.bpos]
theorem Balance.main (a : Balance L I B W g V) (w : Window L I B C W) (o : Overhead E) :
    32*W*(L*I*E*C+L^2*I^2*E) ≤ E^2*B*L^3*V := by
  have he := o.pos
  have hl := w.lpos
  have hi := w.ipos
  have hw := w.wpos
  have hb := w.bpos
  have hv := a.pos
  have h₁ := a.height_base w
  calc
    _ ≤ 32*W*(L*I*E*(2*B*L)+L^2*(I*B)*E) := by
      rw [sq I]
      have := w.high
      gcongr
    _ = 96*E*B*L^2*(I*W) := by ring
    _ ≤ 96*E*B*L^2*(V*L) := mul_le_mul_of_nonneg_left a.diagonal (by positivity)
    _ = 96*E*B*L^3*V := by ring
    _ ≤ _ := by
      have hh : 96*E ≤ E^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith only [o.large]) he.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hb.le) (by positivity)) hv.le
end H1Head.Pascadi.W5.Third.Scale
end
end
/- H1LevelScales -/
section
noncomputable section
open H1.ShortC2 H1Spectrum Finset
namespace H1Head.Pascadi.W5.AllBands
open Real H1Head.Pascadi.WattSeedInput.Iteration
def liftScale (x : ℝ) (n : ℕ) := x^(2/(n:ℝ))
theorem lift_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    liftScale x n ^ n = x^2 := by
  have hn' : (0:ℝ) < n := by positivity
  unfold liftScale
  rw [← Real.rpow_mul_natCast hx.le,div_mul_cancel₀ _ hn'.ne', Real.rpow_two]
theorem lift_epsilon {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x^12)^(1/(6*(n:ℝ))) = liftScale x n := by
  rw [← Real.rpow_natCast_mul hx.le]
  unfold liftScale
  congr 1
  push_cast
  ring
theorem Reserve.of_scale {x E L U : ℝ} {n : ℕ}
    (hx : 512 ≤ x) (hl : 0 < L) (hlx : L ≤ x)
    (he : (2:ℝ)^40 ≤ E) (hr : rho ≤ E) (hel : E ≤ L)
    (hu : 1 ≤ U) (hU : U^n = x^2)
    (ha : factor*factor^n ≤ E) (hb : factor^n*U ≤ E) :
    Reserve L E (x^12) U U (36*n) (3*n) n := by
  have hx' : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hE : 0 ≤ E := le_trans (by norm_num) he
  have hf : 1 ≤ factor^n := one_le_pow₀ (one_le_two.trans factor_ge)
  have hue : U ≤ E := (le_mul_of_one_le_left (zero_le_one.trans hu) hf).trans hb
  have hle : 2 ≤ L := le_trans (by norm_num : (2:ℝ) ≤ 2^40) (he.trans hel)
  have hsq := pow_le_pow_left₀ hl.le hlx 2
  have hg : 1024 ≤ x^4 := by
    exact le_trans (by norm_num : (1024:ℝ) ≤ 512^4) (pow_le_pow_left₀ (by norm_num) hx 4)
  have hxp : x ≤ x^12 := le_self_pow₀ hx' (by decide)
  refine ⟨he,hr,ha,hb,hu,hue,hu,?_,?_,(hue.trans hel).trans (hlx.trans hxp),?_,?_,?_,?_,?_⟩
  · have h₁ := hb.trans hel
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hle hl.le]
  · rw [hU]
    linarith only [hsq,sq_nonneg x]
  · calc
      _ ≤ x^4*x^2 := mul_le_mul (by linarith only [hg]) hsq (sq_nonneg _) (by positivity)
      _ = x^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · calc
      _ ≤ x*(x^2)^2 := mul_le_mul (hr.trans (hel.trans hlx))
        (pow_le_pow_left₀ (sq_nonneg _) hsq 2) (sq_nonneg _) hx₀.le
      _ = x^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  · rw [hU]
    calc
      _ ≤ 4*(16*x^2*x^2)^2 := by gcongr
      _ = 1024*x^8 := by ring
      _ ≤ x^4*x^8 := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by ring
  · rw [mul_comm 36 n,pow_mul,hU]
    exact le_of_eq (by ring)
  · rw [mul_comm 3 n,pow_mul,← pow_mul U 2, mul_comm 2 n,pow_mul,hU]
    exact le_of_eq (by ring)
theorem scale_cut {x L I : ℝ} (hx : 512 ≤ x) (hl : 0 < L) (hlx : L ≤ x)
    (hi : 0 < I) (hil : I ≤ L) :
    (8388608*(I*(2*(8*L*I))))^2 ≤ x^12 := by
  have hx₀ := hl.trans_le hlx
  have hi' := hil.trans hlx
  calc
    _ ≤ (8388608*(x*(2*(8*x*x))))^2 := by gcongr
    _ = 512^6*x^6 := by ring
    _ ≤ x^6*x^6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 6) (by positivity)
    _ = _ := by ring
open Filter Real H1Head.Pascadi.WattSeedInput.Iteration
def liftEnvelope (x : ℝ) (n : ℕ) : ℝ := liftScale x n ^ 2
structure GlobalScale (x : ℝ) (n : ℕ) (A : ℝ) : Prop where
  base : 512 ≤ x
  size : 1 ≤ liftEnvelope x n
  fixed : A ≤ liftEnvelope x n
  epsilon : (x^12)^(1/(6*(n:ℝ))) ≤ liftEnvelope x n
  logarithm : 1+log (x^12) ≤ liftEnvelope x n
  divisors : ∀ d : ℕ, (d:ℝ) ≤ x^12 → (d.divisors.card:ℝ) ≤ liftEnvelope x n
  reserve : ∀ {L : ℝ}, liftEnvelope x n ≤ L → L ≤ x →
    Reserve L (liftEnvelope x n) (x^12) (liftScale x n) (liftScale x n) (36*n) (3*n) n
theorem eventually_global {n : ℕ} (hn : 0 < n) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, GlobalScale x n A := by
  have hn' : (0:ℝ) < n := by positivity
  let η : ℝ := 1/(6*(n:ℝ))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hd⟩ := H1Head.divisorCard_powerEnvelope η hη
  have hU : Tendsto (fun x : ℝ => liftScale x n) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (512:ℝ),hU.eventually_ge_atTop 1,hU.eventually_ge_atTop A,
    hU.eventually_ge_atTop ((2:ℝ)^40),hU.eventually_ge_atTop rho,
    hU.eventually_ge_atTop (factor*factor^n),hU.eventually_ge_atTop (factor^n),
    hU.eventually_ge_atTop C,hU.eventually_ge_atTop (1+η⁻¹)]
    with x hx hu ha he hr hf hg hc ht
  have hx' : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hux : liftScale x n ≤ liftEnvelope x n := le_self_pow₀ hu (by decide)
  have hu₀ := zero_le_one.trans hu
  have hxe : (x^12)^η = liftScale x n := lift_epsilon hx₀ n
  refine ⟨hx,hu.trans hux,ha.trans hux,hxe.trans_le hux,?_,?_,?_⟩
  · refine (one_add_log_le_power hη (one_le_pow₀ hx')).trans ?_
    rw [hxe,liftEnvelope,sq]
    exact mul_le_mul_of_nonneg_right ht hu₀
  · intro d hd'
    refine (hd d).trans ?_
    rw [liftEnvelope,sq]
    exact mul_le_mul hc ((Real.rpow_le_rpow (Nat.cast_nonneg _) hd' hη.le).trans_eq hxe)
      (by positivity) hu₀
  · intro L hel hlx
    have hl := zero_lt_one.trans_le (hu.trans (hux.trans hel))
    exact Reserve.of_scale hx hl hlx (he.trans hux) (hr.trans hux) hel hu
      (lift_pow hx₀ hn) (hf.trans hux)
      ((mul_le_mul_of_nonneg_right hg hu₀).trans_eq (sq _).symm)
theorem GlobalScale.control {x A L I : ℝ} {n : ℕ} (h : GlobalScale x n A)
    (hel : liftEnvelope x n ≤ L) (hlx : L ≤ x) (hi : 0 < I) (hil : I ≤ L) :
    4*L^2 ≤ x^12 ∧ 2*(8*L*I) ≤ x^12 ∧ (8388608*(I*(2*(8*L*I))))^2 ≤ x^12 := by
  have hc := (h.reserve hel hlx).cap
  have hl := hi.trans_le hil
  refine ⟨by linarith only [hc,sq_nonneg L],?_,scale_cut h.base hl hlx hi hil⟩
  calc
    _ ≤ 2*(8*L*L) := by gcongr
    _ ≤ _ := by linarith only [hc,sq_nonneg L]
end H1Head.Pascadi.W5.AllBands
end
end
/- H1AddScaleSavingReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.WattReturn H1Head.BFI
open scoped Classical
open AllBands
def saving (E : ℝ) := (E^48)⁻¹
theorem saving_pos {E : ℝ} (he : 0 < E) : 0 < saving E := by
  unfold saving
  positivity
theorem saving_le {E : ℝ} (he : 1 ≤ E) : saving E ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ he)
end H1Head.Pascadi.W5.Third.Scale
end
end
/- H1AddDirectFourthReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn WattSeedInput.Iteration
open H1Head.Pascadi.Additive
structure Basic (m : WattReturn.Marks) (a : ℤ) (F : Finset ℤ) (M : ℕ) : Prop where
  shift : a ≠ 0
  marks : ∀ s ∈ m.S, 0 < s
  signed : ∀ f ∈ F, f ≠ 0
  diagonal : ∀ f ∈ F, ∀ s ∈ m.S, ∀ i ∈ m.H, ((f*i).natAbs*s).divisors.card ≤ M
  det : ∀ f ∈ F, ∀ y ∈ m.rows a, (WattReturn.det (f*a) y).natAbs.divisors.card ≤ M
end H1Head.Pascadi.W5.Direct
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn WattSeedInput.Iteration
theorem no_alias_one {r : ℕ} {B C : ℝ} (hb : 1 ≤ B) (hc : period r B ≤ C) :
    (r+1)*W5.depth r B C < low C := by
  have h : (1:ℤ) ∈ W5.band (1:ℝ) := (mem_band zero_lt_one _).mpr (by norm_num [Set.mem_Icc])
  simpa using short_clear (zero_lt_one.trans_le hb) hc zero_lt_one hb 1 h
end H1Head.Pascadi.W5.Direct
end
end
/- H1AddDirectSavingReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn WattSeedInput.Iteration
open H1Head.Pascadi.W5.Third.Scale
def extent (L I W : ℝ) := 8*L*(2*I*W)
variable {s : Shape} {a : ℤ} {E X L I B C W : ℝ}
theorem freq_big (ha : a.natAbs = 2) (hw : 0 < W)
    {f : ℤ} (hf : f ∈ W5.band W) {y : W6Index} (hy : y ∈ s.marks.rows a) :
    ((det (f*a) y).natAbs:ℝ) ≤ extent s.L s.I W := by
  rw [det,mul_assoc,Int.natAbs_mul,Nat.cast_mul]
  have h := ((mem_band hw f).mp hf).2
  have hl := s.lpos
  have hi := s.ipos
  refine (mul_le_mul h (s.freq_bound ha y hy) (Nat.cast_nonneg _) (by positivity)).trans ?_
  unfold Shape.length extent
  nlinarith only [show 0 ≤ (s.L:ℝ)*s.I*W by positivity]
theorem basic_of_window (h : s.Control E X) (ha : a.natAbs = 2) (hw : 0 < W)
    (hx : extent s.L s.I W ≤ X) : Basic s.marks a (W5.band W) ⌊E⌋₊ := by
  refine ⟨fun h => by simp [h] at ha,fun _ ht => s.dyad.active ht,
    fun _ hf => band_ne hw hf,?_,?_⟩
  · intro f hf t ht i hi
    apply Nat.le_floor
    apply h.divisors
    rw [Int.natAbs_mul,Nat.cast_mul,Nat.cast_mul, mul_assoc]
    have hl := s.lpos
    have hi' := s.ipos
    refine le_trans ?_ hx
    refine (mul_le_mul ((mem_band hw f).mp hf).2 (s.product_bound hi ht)
      (by positivity) (by positivity)).trans ?_
    unfold extent
    nlinarith only [show 0 ≤ (s.L:ℝ)*s.I*W by positivity]
  · intro f hf y hy
    exact Nat.le_floor (h.divisors _ ((freq_big ha hw hf hy).trans hx))
theorem extent_le (w : Third.Scale.Window L I B C W) : 2*extent L I W ≤ 32*L^2 := by
  unfold extent
  nlinarith only [mul_le_mul_of_nonneg_left w.span w.lpos.le]
end H1Head.Pascadi.W5.Direct
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2 H1Head.BFI
open scoped InnerProductSpace ContDiff ComplexConjugate Topology Classical
namespace H1Head.Pascadi.W5.Direct
open H1Head.Pascadi.WattReturn WattSeedInput.Iteration
open H1Head.Pascadi.W5.Third.Scale
structure Conditions (E L H₀ B F : ℝ) : Prop where
  diagonal : E^48*H₀*F ≤ L
  step : E^196*H₀^2*L*F^2 ≤ B^2
  direct : E^96*H₀^2*F ≤ B
namespace Conditions
variable {E L H₀ B F W : ℝ}
theorem height (h : Conditions E L H₀ B F) (he : 1 ≤ E) (hi : 0 < H₀) (hf : 1 ≤ F) : H₀ ≤ L :=
  ((le_mul_of_one_le_left hi.le (one_le_pow₀ he)).trans
    (le_mul_of_one_le_right (by have := zero_lt_one.trans_le he; positivity) hf)).trans h.diagonal
theorem band (h : Conditions E L H₀ B F) (he : 1 ≤ E) (hl : 0 < L) (hi : 0 < H₀) (hw : 1 ≤ W) (hf : W ≤ F) :
    Balance L H₀ B W 1 (saving E) ∧ H₀^2*W ≤ B*saving E^2 := by
  have he₀ := zero_lt_one.trans_le he
  have hv := saving_pos he₀
  have hF := zero_lt_one.trans_le (hw.trans hf)
  have h₁ : H₀*W ≤ saving E*L := by
    rw [saving,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    refine (le_of_eq (by ring : H₀*W*E^48 = E^48*H₀*W)).trans ?_
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans h.diagonal
  have h₂ : H₀^2*(L*W)*1 ≤ (B*saving E)^2 := by
    rw [mul_one,mul_pow,saving,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ = E^96*H₀^2*L*W := by ring
      _ ≤ E^196*H₀^2*L*F^2 := by
        have h₁ := pow_le_pow_right₀ he (by decide : 96 ≤ 196)
        have h₂ := hf.trans (le_self_pow₀ (hw.trans hf) (by decide : (2:ℕ) ≠ 0))
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₁ (sq_nonneg H₀)) hl.le) h₂ (zero_le_one.trans hw) (by positivity)
      _ ≤ _ := h.step
  refine ⟨⟨le_rfl,hv,saving_le he,h₁,h₂⟩,?_⟩
  rw [saving,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring : H₀^2*W*(E^48)^2 = E^96*H₀^2*W)).trans
    ((mul_le_mul_of_nonneg_left hf (by positivity)).trans h.direct)
end Conditions
end H1Head.Pascadi.W5.Direct
end
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open H1Head.Pascadi H1Head.Pascadi.W5 H1Head.Pascadi.Additive
open scoped Classical ComplexConjugate

open H1Head.Pascadi
open H1Head.Pascadi.W5
open H1Head.Pascadi.W5.AllBands
open H1Head.Pascadi.W5.Third
open H1Head.Pascadi.W5.Third.Scale
open H1Head.Pascadi.Additive
open H1Head.Pascadi.W5.Direct H1Head.Pascadi.W5.Third.Scale
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

private theorem dyadicShape (L I : ℕ) (A : ℤ) (S : Finset ℕ)
    (hL : 8 ≤ L) (hI : 1 ≤ I) (hA : -(I:ℤ) ≤ A) (hA' : A ≤ 0)
    (hS : S.card ≤ L) (hS' : ∀ s ∈ S, L ≤ s ∧ s ≤ 2*L) :
    ∃ sh : Shape, sh.L = L ∧ sh.I = I ∧ sh.A = A ∧ sh.S = S := by
  have hdy : Dyad S L := ⟨by exact_mod_cast (show 1 ≤ L by omega),
    fun s hs => by exact_mod_cast (hS' s hs).1,
    fun s hs => by exact_mod_cast (hS' s hs).2,
    by exact_mod_cast hS⟩
  exact ⟨⟨S,L,A,I,hL,hdy,hI,hA,hA'⟩,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn r
  let c : ℝ := max (max (256*((r:ℝ)+1)) ((4:ℝ)^(r+1))) wattReferenceDiagonal
  filter_upwards [eventually_global hn c] with x hg
  intro E L Z A a S B C W u v J hL hZ hA hA' hS hS' ha hB _hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  intro R P F Q g β l t M G
  obtain ⟨sh,rfl,rfl,rfl,rfl⟩ := dyadicShape L Z A S hL hZ hA hA' hS hS'
  change liftEnvelope x n ≤ sh.L at hE
  have hsize : 1 ≤ E := hg.size
  have he := zero_lt_one.trans_le hsize
  have hb : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hB
  have hw : 0 < W := zero_lt_one.trans_le hW
  have h4 : (4:ℝ)^(r+1) ≤ E := (le_max_right _ _).trans ((le_max_left _ _).trans hg.fixed)
  have hr : 256*((r:ℝ)+1) ≤ E := (le_max_left _ _).trans ((le_max_left _ _).trans hg.fixed)
  have reserve := hg.reserve hE hLX
  have overhead : Overhead E := ⟨reserve.large,(le_max_right _ _).trans hg.fixed⟩
  have cnd : Direct.Conditions E sh.L sh.I B W := ⟨hD,hstep,hcut⟩
  have hZx := cnd.height hsize sh.ipos hW
  obtain ⟨hctl₁,hctl₂,hctl₃⟩ := hg.control hE hLX sh.ipos hZx
  have ctl : sh.Control E (x^12) :=
    ⟨hsize,hctl₁,hctl₂,hctl₃,hg.logarithm,hg.divisors⟩
  obtain ⟨bal,_⟩ := cnd.band hsize sh.lpos sh.ipos hW le_rfl
  have win : Window sh.L sh.I B C W :=
    ⟨by exact_mod_cast hL,by exact_mod_cast hZ,hB,(by linarith only [hC.1]),hC.2,hW,
      bal.diagonal.trans (mul_le_of_le_one_left sh.lpos.le bal.saving)⟩
  have hp : period r B ≤ C := by
    unfold period
    linarith only [win.low,mul_le_mul_of_nonneg_right (hr.trans hE) hb.le]
  have hc : 0 < C := (div_pos (mul_pos hb sh.lpos) (by norm_num : (0:ℝ)<4)).trans_le hC.1
  have hR : 0 < R := (depth_pair r hb hp).1
  have hRdef : R = depth r B C := rfl
  have hQdef : Q = mods C := rfl
  have hFdef : F = band W := by simp only [F,P,band,indices,one_mul]
  let m := sh.marks
  have hX : extent sh.L sh.I W ≤ x^12 := by
    linarith only [extent_le win,reserve.cap,sq_nonneg (sh.L:ℝ)]
  have hbasic := basic_of_window ctl ha hw hX
  have hP : 2*period r B ≤ E*B := by
    unfold period
    have hh' : 128*((r:ℝ)+1) ≤ E := by linarith only [hr,Nat.cast_nonneg (α:=ℝ) r]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hh' hb.le)
  have hmain₀ : mainFee m.S m.H ⌊E⌋₊ C W ≤ E^2*B*(sh.L:ℝ)^3*saving E := by
    rw [mainFee,sh.axis_count]
    refine le_trans ?_ (bal.main win overhead)
    have hm : (⌊E⌋₊:ℝ) ≤ E := Nat.floor_le he.le
    have hs : (m.S.card:ℝ) ≤ sh.L := sh.dyad.count
    have hi : (0:ℝ) ≤ sh.I := Nat.cast_nonneg _
    have first : (m.S.card:ℝ)*sh.I*⌊E⌋₊*C ≤ (sh.L:ℝ)*sh.I*E*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hs hi) hm
        (Nat.cast_nonneg _) (mul_nonneg sh.lpos.le hi)) hc.le
    have second : (m.S.card:ℝ)^2*(sh.I:ℝ)^2*⌊E⌋₊ ≤ (sh.L:ℝ)^2*(sh.I:ℝ)^2*E :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) (sq_nonneg _))
        hm (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (add_le_add first second) (mul_nonneg (by norm_num) hw.le)
  have hmain : 2*period r B*mainFee m.S m.H ⌊E⌋₊ C W ≤ E^3*B^2*(sh.L:ℝ)^3*saving E := by
    exact (mul_le_mul hP hmain₀ (mainFee_pos _ _ _ hc hw) (by positivity)).trans_eq (by ring)
  have ht : ∀ c∈Q, 8*π*R*B≤c := by
    intro c hq
    have hcap : (R:ℝ)*64*((r:ℝ)+1)*B ≤ C := by
      have hd : 0 < 64*((r:ℝ)+1)*B := by positivity
      have hh := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ C/(64*((r:ℝ)+1)*B) by positivity))
      linarith only [hh]
    have hπ : 8*π ≤ (64:ℝ)*((r:ℝ)+1)/2 := by
      have hnat : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
      linarith only [Real.pi_lt_four,hnat]
    have hl : C/2 ≤ (c:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Icc.mp hq).1)
    calc
      _ ≤ (64*((r:ℝ)+1)/2)*R*B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg _)) hb.le
      _ = ((R:ℝ)*64*((r:ℝ)+1)*B)/2 := by ring
      _ ≤ C/2 := div_le_div_of_nonneg_right hcap (by norm_num)
      _ ≤ c := hl
  refine ⟨low_pos hc,hR,no_alias_one (le_trans (by norm_num) hB) hp,ht,?_,?_,?_⟩
  · exact fun f hf s hs i hi => hbasic.diagonal f (hFdef ▸ hf) s hs i hi
  · intro f hf p hp'
    have he := mem_filter.mp hp'
    have hs := (mem_product.mp he.1).1
    have hJ := (mem_product.mp (mem_product.mp he.1).2).1
    have hp₀ : (p.1,p.2.1,0) ∈ m.rows a := by
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_product.mpr ⟨hJ,mem_singleton_self _⟩⟩,he.2⟩
    exact hbasic.det f (hFdef ▸ hf) (p.1,p.2.1,0) hp₀
  · have hfee := (short_fee m.S m.H ⌊E⌋₊ hb hc hw hp).trans hmain
    rw [← hFdef,← hQdef,← hRdef] at hfee
    simpa only [G,l,t,M,m,Shape.marks,H1Head.Pascadi.Additive.axis,J,elementary,low,top,saving] using hfee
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
