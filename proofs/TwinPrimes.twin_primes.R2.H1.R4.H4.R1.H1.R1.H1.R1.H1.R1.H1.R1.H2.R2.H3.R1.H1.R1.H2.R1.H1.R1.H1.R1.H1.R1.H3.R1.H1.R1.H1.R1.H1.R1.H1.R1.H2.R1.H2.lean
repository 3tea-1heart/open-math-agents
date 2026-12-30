import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
open Real
namespace H1.ShortC2
noncomputable section
def bfiCompletedRegularCost (C D R N : ℝ) : ℝ := C*(R+N)*(C+D*R)
end
end H1.ShortC2
end

section
open Real
namespace H1.ShortC2
noncomputable section
def bfiCompletedExceptionalCost (C D R N : ℝ) : ℝ :=
  C^2*D*sqrt ((R+N)*R)*(1+D*R/C)^(1/6:ℝ)
end
end H1.ShortC2
end

section
open Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
def completedPoissonScale (C M N R : ℝ) : ℝ := sqrt (M*N/R)/C
end
end H1.ShortC2
end

section
open Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
theorem completedPoissonScale_pos {C M N R : ℝ} (hC : 0 < C)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) : 0 < completedPoissonScale C M N R :=
  div_pos (sqrt_pos.2 (div_pos (mul_pos hM hN) hR)) hC
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
def bfiSignedFrequency (positive : Bool) : ℕ ↪ ℤ :=
  ⟨if positive then fun n => (n:ℤ) else fun n => -(n:ℤ),by
    cases positive
    · exact fun a b h => Int.ofNat_inj.1 (neg_injective h)
    · exact fun a b h => Int.ofNat_inj.1 h⟩
end
end H1.ShortC2
end

section
open Finset Real H1.ShortC2
namespace H1Transfer
noncomputable section
theorem bfi_first_completed_tail_box {C D : ℝ} (hC : 0 < C) (hD : 1 ≤ D) :
    1 ≤ D*2^(Nat.log 2 ⌈C⌉₊+1)/C := by
  have hceil : (⌈C⌉₊:ℝ) ≤ (2:ℝ)^(Nat.log 2 ⌈C⌉₊+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) ⌈C⌉₊).le
  exact (one_le_div hC).2 ((Nat.le_ceil C).trans (hceil.trans (le_mul_of_one_le_left (by positivity) hD)))
end
end H1Transfer
end

section
open Real H1Spectrum
namespace H1.ShortC2
noncomputable section
theorem completed_high_frequency_decay_le {s : ℝ} (hs : 1 ≤ s) :
    (max 1 s)^2/(1+s^2)^2 ≤ 1/s^2 := by
  rw [max_eq_right hs]
  have h : 0 < s := zero_lt_one.trans_le hs
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [← pow_two,one_mul] using
    pow_le_pow_left₀ (sq_nonneg s) (le_add_of_nonneg_left (zero_le_one' ℝ) : s^2 ≤ 1+s^2) 2
end
end H1.ShortC2
end

section
open Finset Real H1.ShortC2
open scoped ContDiff ComplexConjugate
namespace H1Transfer
noncomputable section
def bfiCompletedDyadCost (C D R N P F ε : ℝ) : ℝ :=
  let X := completedPoissonScale C P N R
  let A := bfiCompletedRegularCost C D R N
  let E := bfiCompletedExceptionalCost C D R N
  let s := D*P/C
  ((max 1 s)^2/(1+s^2)^2)*
    ((1+|log X|)^2*(sqrt (8*A)+sqrt (4*(P*(R+P))^ε*(A+E)))+
      F*sqrt (sqrt (C^3*N^5/(D^3*R))))
end
end H1Transfer
end

section
open Finset Real H1.ShortC2
open scoped ContDiff ComplexConjugate
namespace H1Transfer
noncomputable section
theorem bfiCompletedDyadCost_nonneg {C D R N P F ε : ℝ} (hF : 0 ≤ F) :
    0 ≤ bfiCompletedDyadCost C D R N P F ε := by
  unfold bfiCompletedDyadCost
  positivity
end
end H1Transfer
end

section
open Finset Real H1.ShortC2
open scoped ContDiff
namespace H1Transfer
noncomputable section
theorem bfi_maskedDyadMass_le (T : Finset (ℤ × ℕ)) (a : ℤ × ℕ → ℂ)
    (Q S : Finset ℕ) (τ : Bool) :
    (∑ r ∈ Q,∑ m ∈ S,‖if (bfiSignedFrequency τ m,r) ∈ T then a (bfiSignedFrequency τ m,r) else 0‖^2) ≤
      ∑ p ∈ T,‖a p‖^2 := by
  classical
  let e : ℕ × ℕ ↪ ℤ × ℕ := ⟨fun p => (bfiSignedFrequency τ p.1,p.2),fun u v h =>
    Prod.ext ((bfiSignedFrequency τ).injective (congrArg (fun p : ℤ × ℕ => p.1) h))
      (congrArg (fun p : ℤ × ℕ => p.2) h)⟩
  let f (p : ℤ × ℕ) := ‖if p ∈ T then a p else 0‖^2
  have he : (∑ r ∈ Q,∑ m ∈ S,f (bfiSignedFrequency τ m,r)) = ∑ p ∈ (S ×ˢ Q).map e,f p := by
    rw [sum_map,sum_product,sum_comm] <;> rfl
  change (∑ r ∈ Q,∑ m ∈ S,f (bfiSignedFrequency τ m,r)) ≤ _
  rw [he,show (∑ p ∈ (S ×ˢ Q).map e,f p) = ∑ p ∈ (((S ×ˢ Q).map e).filter (· ∈ T)),‖a p‖^2 by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∈ T <;> simp [f,hp]]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2) (fun _ _ _ => sq_nonneg _)
end
end H1Transfer
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem bfiSignedFrequency_not (positive : Bool) (m : ℕ) :
    bfiSignedFrequency (!positive) m = -(bfiSignedFrequency positive m) := by
  cases positive <;> simp [bfiSignedFrequency]
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
def completedFrequencyDecay (s : ℝ) : ℝ := (max 1 s)^2/(1+s^2)^2
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem completedFrequencyDecay_le_one {s : ℝ} : completedFrequencyDecay s ≤ 1 := by
  by_cases h : s ≤ 1
  · unfold completedFrequencyDecay
    rw [max_eq_left h,one_pow,div_le_iff₀ (by positivity),one_mul]
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_add_of_nonneg_right (sq_nonneg s)) 2
  · have hs := (lt_of_not_ge h).le
    exact (completed_high_frequency_decay_le hs).trans (div_le_one (by positivity) |>.2
      (by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hs 2))
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem completedFrequencyDecay_shift_le {s : ℝ} (hs : 1 ≤ s) (j : ℕ) :
    completedFrequencyDecay (s*2^j) ≤ (1/4:ℝ)^j := by
  have hp : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have h : (2:ℝ)^j ≤ s*2^j := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^j)
  refine (completed_high_frequency_decay_le (hp.trans h)).trans ?_
  calc
    _ ≤ 1/((2:ℝ)^j)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) h 2)
    _ = _ := by
      rw [← pow_mul,Nat.mul_comm j 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num,div_pow,one_pow]
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem sum_completedFrequencyDecay_high_le {D C : ℝ} {j₀ : ℕ} (h : 1 ≤ D*2^j₀/C) (m : ℕ) :
    (∑ j ∈ range m,completedFrequencyDecay (D*2^(j₀+j)/C)) ≤ 4/3 := by
  calc
    _ ≤ ∑ j ∈ range m,(1/4:ℝ)^j := by
      apply sum_le_sum
      intro j _
      rw [pow_add,show D*((2:ℝ)^j₀*2^j)/C = (D*2^j₀/C)*2^j by ring]
      exact completedFrequencyDecay_shift_le h j
    _ ≤ _ := by
      have hsum := geom_sum_mul_neg (1/4:ℝ) m
      have hp : 0 ≤ (1/4:ℝ)^m := by positivity
      linarith only [hsum,hp]
end
end H1.ShortC2
end

section
open Finset
namespace H1.ShortC2
noncomputable section
theorem sum_completedFrequencyDecay_le {D C : ℝ} {j₀ : ℕ} (h : 1 ≤ D*2^j₀/C) (m : ℕ) :
    (∑ j ∈ range m,completedFrequencyDecay (D*2^j/C)) ≤ (j₀:ℝ)+4/3 := by
  let f (j : ℕ) := completedFrequencyDecay (D*2^j/C)
  have hFirst (k : ℕ) : (∑ j ∈ range k,f j) ≤ k := by
    simpa using (sum_le_sum (fun j (_ : j ∈ range k) =>
      completedFrequencyDecay_le_one (s := D*2^j/C)) : (∑ j ∈ range k,f j) ≤ ∑ j ∈ range k,(1:ℝ))
  change (∑ j ∈ range m,f j) ≤ _
  by_cases hm : m ≤ j₀
  · exact (hFirst m).trans ((show (m:ℝ) ≤ j₀ by exact_mod_cast hm).trans
      (le_add_of_nonneg_right (by positivity)))
  · have he : m = j₀+(m-j₀) := by omega
    conv_lhs => rw [he]
    rw [sum_range_add]
    exact add_le_add (hFirst j₀) (by
      simpa only [f,add_comm] using sum_completedFrequencyDecay_high_le h (m-j₀))
end
end H1.ShortC2
end

section
open Finset Real H1.ShortC2
namespace H1Transfer
noncomputable section
def bfiCompletedBudget (C D R N P F ε : ℝ) : ℝ :=
  let A := bfiCompletedRegularCost C D R N
  let E := bfiCompletedExceptionalCost C D R N
  (1+log (C*(1+P*N+R)))^2*(sqrt (8*A)+sqrt (4*(P*(R+P))^ε*(A+E)))+
    F*sqrt (sqrt (C^3*N^5))
end
end H1Transfer
end

section
open Finset Real H1.ShortC2
namespace H1Transfer
noncomputable section
private theorem bfi_completed_costs_mono {C D R N C₀ D₀ R₀ N₀ : ℝ}
    (hc : 0 < C) (hd : 0 < D) (hr : 0 < R) (hn : 0 < N)
    (hCC : C ≤ C₀) (hDD : D ≤ D₀) (hRR : R ≤ R₀) (hNN : N ≤ N₀) :
    bfiCompletedRegularCost C D R N ≤ bfiCompletedRegularCost C₀ D₀ R₀ N₀ ∧
      bfiCompletedExceptionalCost C D R N ≤ bfiCompletedExceptionalCost C₀ D₀ R₀ N₀ := by
  have hc₀ := hc.trans_le hCC
  have hd₀ := hd.trans_le hDD
  have hr₀ := hr.trans_le hRR
  have hn₀ := hn.trans_le hNN
  constructor
  · unfold bfiCompletedRegularCost
    gcongr
  · have hConvert {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
        c^2*(1+d*r/c)^(1/6:ℝ) = c^(11/6:ℝ)*(c+d*r)^(1/6:ℝ) := by
      rw [show 1+d*r/c = (c+d*r)/c by field_simp [hc.ne'],div_rpow (by positivity) hc.le]
      have hRatio : c^2/c^(1/6:ℝ) = c^(11/6:ℝ) := by
        rw [← rpow_natCast c 2,← rpow_sub hc]
        norm_num
      calc
        _ = (c^2/c^(1/6:ℝ))*(c+d*r)^(1/6:ℝ) := by ring
        _ = _ := by rw [hRatio]
    unfold bfiCompletedExceptionalCost
    rw [show C^2*D*sqrt ((R+N)*R)*(1+D*R/C)^(1/6:ℝ) =
      (C^2*(1+D*R/C)^(1/6:ℝ))*(D*sqrt ((R+N)*R)) by ring,
      show C₀^2*D₀*sqrt ((R₀+N₀)*R₀)*(1+D₀*R₀/C₀)^(1/6:ℝ) =
      (C₀^2*(1+D₀*R₀/C₀)^(1/6:ℝ))*(D₀*sqrt ((R₀+N₀)*R₀)) by ring,
      hConvert hc hd hr,hConvert hc₀ hd₀ hr₀]
    gcongr
end
end H1Transfer
end

section
open Finset Real H1.ShortC2
namespace H1Transfer
noncomputable section
private theorem abs_log_completedPoissonScale_le {C P N R C₀ P₀ N₀ R₀ : ℝ}
    (hC : 1 ≤ C) (hP : 1 ≤ P) (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hCC : C ≤ C₀) (hPP : P ≤ P₀) (hNN : N ≤ N₀) (hRR : R ≤ R₀) :
    |log (completedPoissonScale C P N R)| ≤ log (C₀*(1+P₀*N₀+R₀)) := by
  let X := completedPoissonScale C P N R
  let U := C₀*(1+P₀*N₀+R₀)
  have hc := zero_lt_one.trans_le hC
  have hp := zero_lt_one.trans_le hP
  have hn := zero_lt_one.trans_le hN
  have hr := zero_lt_one.trans_le hR
  have hx := completedPoissonScale_pos hc hp hn hr
  have hPN : 1 ≤ P*N := by nlinarith only [mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hN),hP,hN]
  have hUpper : X ≤ P*N := by
    change sqrt (P*N/R)/C ≤ P*N
    have ht : sqrt (P*N) ≤ P*N := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1
      rw [sq_sqrt (by positivity),pow_two]
      exact le_mul_of_one_le_right (by positivity) hPN
    exact (div_le_self (sqrt_nonneg _) hC).trans
      ((sqrt_le_sqrt (div_le_self (mul_nonneg hp.le hn.le) hR)).trans ht)
  have hLower : (C*R)⁻¹ ≤ X := by
    have h : R⁻¹ ≤ sqrt (P*N/R) := by
      have hu : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have hv : R⁻¹ ≤ sqrt (R⁻¹) := by
        apply le_sqrt_of_sq_le
        rw [pow_two]
        exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) hu
      exact hv.trans (sqrt_le_sqrt (by rw [← one_div]; exact div_le_div_of_nonneg_right hPN hr.le))
    rw [show (C*R)⁻¹ = R⁻¹/C by rw [mul_inv,div_eq_mul_inv,mul_comm]]
    exact div_le_div_of_nonneg_right h hc.le
  have hOne : 1 ≤ C₀ := hC.trans hCC
  have hc₀ := hc.trans_le hCC
  have hp₀ := hp.trans_le hPP
  have hn₀ := hn.trans_le hNN
  have hr₀ := hr.trans_le hRR
  have hU : 0 < U := by dsimp only [U]; positivity
  have hU₁ : P*N ≤ U := by
    have h : P*N ≤ P₀*N₀ := by gcongr
    refine h.trans ?_
    dsimp only [U]
    exact (by linarith only [show 0 ≤ R₀ from hr.le.trans hRR] : P₀*N₀ ≤ 1+P₀*N₀+R₀).trans
      (le_mul_of_one_le_left (by positivity) hOne)
  have hU₂ : C*R ≤ U := by
    dsimp only [U]
    exact mul_le_mul hCC (by linarith only [hRR,show 0 ≤ P₀*N₀ by positivity]) hr.le (by positivity)
  change |log X| ≤ log U
  apply abs_le.2
  refine ⟨?_,log_le_log hx (hUpper.trans hU₁)⟩
  rw [← log_inv]
  exact log_le_log (inv_pos.2 hU) ((inv_le_inv₀ hU (mul_pos hc hr)).2 hU₂ |>.trans hLower)
end
end H1Transfer
end

section
open Finset Real H1.ShortC2
namespace H1Transfer
noncomputable section
theorem bfiCompletedDyadCost_le {C D R N P C₀ D₀ R₀ N₀ P₀ F ε : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hR : 1 ≤ R) (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hCC : C ≤ C₀) (hDD : D ≤ D₀) (hRR : R ≤ R₀) (hNN : N ≤ N₀) (hPP : P ≤ P₀)
    (hF : 0 ≤ F) (hε : 0 ≤ ε) :
    bfiCompletedDyadCost C D R N P F ε ≤ completedFrequencyDecay (D*P/C)*
      bfiCompletedBudget C₀ D₀ R₀ N₀ P₀ F ε := by
  have hc := zero_lt_one.trans_le hC
  have hd := zero_lt_one.trans_le hD
  have hr := zero_lt_one.trans_le hR
  have hn := zero_lt_one.trans_le hN
  have hp := zero_lt_one.trans_le hP
  have hp₀ := hp.trans_le hPP
  have hr₀ := hr.trans_le hRR
  have hc₀ := hc.trans_le hCC
  have hC₀ : 0 ≤ C₀ := hc₀.le
  obtain ⟨ha,he⟩ := bfi_completed_costs_mono hc hd hr hn hCC hDD hRR hNN
  have hTail : C^3*N^5/(D^3*R) ≤ C₀^3*N₀^5 := by
    have h : 1 ≤ D^3*R := by
      simpa only [one_mul] using mul_le_mul (one_le_pow₀ hD) hR zero_le_one (by positivity : 0 ≤ D^3)
    exact (div_le_self (by positivity) h).trans (by gcongr)
  have hLog := abs_log_completedPoissonScale_le hC hP hN hR hCC hPP hNN hRR
  have hGrow : (P*(R+P))^ε ≤ (P₀*(R₀+P₀))^ε := by gcongr
  have hCosts : 0 ≤ bfiCompletedRegularCost C D R N + bfiCompletedExceptionalCost C D R N := by
    unfold bfiCompletedRegularCost bfiCompletedExceptionalCost
    positivity
  unfold bfiCompletedDyadCost bfiCompletedBudget completedFrequencyDecay
  dsimp only
  gcongr
end
end H1Transfer
end

section
open Finset Real H1.ShortC2
namespace H1Transfer
noncomputable section
theorem sum_bfiCompletedDyadCost_le {C D C₀ D₀ F ε : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hCC : C ≤ C₀) (hDD : D ≤ D₀) {R N J : ℕ} (hR : 0 < R) (hN : 0 < N) (hJ : 0 < J)
    (hF : 0 ≤ F) (hε : 0 ≤ ε) {j₀ : ℕ} (hj₀ : 1 ≤ D*2^j₀/C) :
    (∑ r ∈ range (Nat.log 2 R+1),∑ n ∈ range (Nat.log 2 N+1),∑ j ∈ range (Nat.log 2 J+1),
      bfiCompletedDyadCost C D (2^r) (2^n) (2^j) F ε) ≤
      ((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j₀:ℝ)+4/3)*
        bfiCompletedBudget C₀ D₀ R N J F ε := by
  let M := bfiCompletedBudget C₀ D₀ R N J F ε
  have hM : 0 ≤ M := by unfold M bfiCompletedBudget; positivity
  have hPow {U k : ℕ} (hU : 0 < U) (hk : k ∈ range (Nat.log 2 U+1)) :
      1 ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (U:ℝ) := by
    have hk' : k ≤ Nat.log 2 U := by have := mem_range.1 hk; omega
    refine ⟨one_le_pow₀ (by norm_num),?_⟩
    exact_mod_cast ((pow_le_pow_right₀ (show 1 ≤ (2:ℕ) by decide) hk').trans
      (Nat.pow_log_le_self 2 hU.ne'))
  have hBox (r : ℕ) (hr : r ∈ range (Nat.log 2 R+1)) (n : ℕ) (hn : n ∈ range (Nat.log 2 N+1)) :
      (∑ j ∈ range (Nat.log 2 J+1),bfiCompletedDyadCost C D (2^r) (2^n) (2^j) F ε) ≤ ((j₀:ℝ)+4/3)*M := by
    calc
      _ ≤ ∑ j ∈ range (Nat.log 2 J+1),completedFrequencyDecay (D*2^j/C)*M := by
        apply sum_le_sum
        intro j hj
        exact bfiCompletedDyadCost_le hC hD (hPow hR hr).1 (hPow hN hn).1 (hPow hJ hj).1
          hCC hDD (hPow hR hr).2 (hPow hN hn).2 (hPow hJ hj).2 hF hε
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_completedFrequencyDecay_le hj₀ _) hM
  calc
    _ ≤ ∑ _r ∈ range (Nat.log 2 R+1),∑ _n ∈ range (Nat.log 2 N+1),((j₀:ℝ)+4/3)*M := by
      exact sum_le_sum (fun r hr => sum_le_sum (fun n hn => hBox r hr n hn))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring
end
end H1Transfer
end

noncomputable section
open Real Finset Filter H1Transfer H1.ShortC2
open scoped Classical BigOperators ComplexConjugate ContDiff
namespace LowSum197
theorem signed_cut_bill :
  ∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=(1:ℝ)*(K:ℝ)^(2*e);
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let d(U l:ℕ):=(Finset.Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let c(r n j:ℕ):ℝ:=let R:ℝ:=2^r;let N:ℝ:=2^n;let P:ℝ:=2^j;
    let x:=sqrt (P*N/R)/C;let s:=D*P/C;let u:=C*(R+N)*(C+D*R);
    let h:=C^2*D*sqrt ((R+N)*R)*(1+D*R/C)^(1/6:ℝ);
    ((max 1 s)^2/(1+s^2)^2)*((1+|log x|)^2*(sqrt (8*u)+sqrt (4*(P*(R+P))^e*(u+h)))+F*sqrt (sqrt (C^3*N^5/(D^3*R))));
  ∀ (f:(ℤ×ℕ)→ℤ→ℂ),(∀ (z:ℕ)(m s:ℤ),f (m,z) (-s)=conj (f (-m,z) s))→∀ L:ℝ,0≤L→
  (∀ r∈range (Nat.log 2 R+1),∀ n∈range (Nat.log 2 N+1),∀ j∈range (Nat.log 2 J+1),
  sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C<1/32→∀ (τ:Bool)(b:ℤ×ℕ→ℂ),
  ‖∑ z∈d R r,∑ m∈d N n,b (sg τ m,z)*∑ v∈d J j,f (sg τ m,z) (v:ℤ)‖≤
  L*c r n j*sqrt (∑ z∈d R r,∑ m∈d N n,‖b (sg τ m,z)‖^2))→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let y(r n j:ℕ):ℂ:=∑ σ:Bool,∑ τ:Bool,∑ z∈d R r,∑ m∈d N n,
    (if (sg τ m,z)∈T then a (sg τ m,z) else 0)*∑ u∈d J j,f (sg τ m,z) (sg σ u);
  ‖∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),
    if (1/32 : ℝ) ≤ sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C then 0 else y r n j‖≤(4*L)*V*sqrt (∑ p∈T,‖a p‖^2) := by
  classical
  intro C D hC hD R N J hR hN hJ K e F j₀ u h b V d sg c f hs L hL hp T a hT y
  let A:=range (Nat.log 2 R+1)
  let G:=range (Nat.log 2 N+1)
  let U:=range (Nat.log 2 J+1)
  let hi (r n j : ℕ) : Prop := (1/32 : ℝ) ≤ sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C
  let mask (p:ℤ×ℕ):ℂ:=if p∈T then a p else 0
  let E:=sqrt (∑ p∈T,‖a p‖^2)
  let atom (r n j:ℕ)(σ τ:Bool)(a':ℤ×ℕ→ℂ):ℂ:=
    ∑ z∈d R r,∑ m∈d N n,a' (sg τ m,z)*∑ v∈d J j,f (sg τ m,z) (sg σ v)
  have hF : 0≤F := by dsimp only [F]; positivity
  have hc (r n j:ℕ) : 0≤c r n j := bfiCompletedDyadCost_nonneg hF
  have he : 0≤e := by norm_num [e]
  have hprice := sum_bfiCompletedDyadCost_le hC hD le_rfl le_rfl hR hN hJ hF he
    (bfi_first_completed_tail_box (zero_lt_one.trans_le hC) hD)
  have hprice' : (∑ r∈A,∑ n∈G,∑ j∈U,c r n j)≤V := hprice
  have hsg (t:Bool)(v:ℕ) : sg (!t) v = -(sg t v) := by cases t <;> simp [sg]
  have hpoint (r:ℕ)(hr:r∈A)(n:ℕ)(hn:n∈G)(j:ℕ)(hj:j∈U)(hh:¬hi r n j)(σ τ:Bool) :
      ‖atom r n j σ τ mask‖≤L*c r n j*E := by
    have hlt : sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C<1/32 := lt_of_not_ge hh
    have hm : sqrt (∑ z∈d R r,∑ m∈d N n,‖mask (sg τ m,z)‖^2)≤E :=
      by
        cases τ
        · exact sqrt_le_sqrt (bfi_maskedDyadMass_le T a (d R r) (d N n) false)
        · exact sqrt_le_sqrt (bfi_maskedDyadMass_le T a (d R r) (d N n) true)
    have hhpos (t:Bool)(y':ℤ×ℕ→ℂ) : ‖atom r n j true t y'‖≤
        L*c r n j*sqrt (∑ z∈d R r,∑ m∈d N n,‖y' (sg t m,z)‖^2) :=
      hp r hr n hn j hj hlt t y'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_nonneg hL (hc _ _ _)))
    cases σ
    · let a' (p:ℤ×ℕ):ℂ:=conj (mask (-p.1,p.2))
      have ha (z m:ℕ) : a' (sg (!τ) m,z) = conj (mask (sg τ m,z)) := by simp only [a',hsg,neg_neg]
      have hrow (z m v:ℕ) : f (sg τ m,z) (sg false v)=conj (f (sg (!τ) m,z) (sg true v)) := by
        rw [hsg]; exact hs z (sg τ m) (v:ℤ)
      have hstar (v:ℂ) : conj (conj v)=v := star_star v
      have eqn : atom r n j false τ mask=conj (atom r n j true (!τ) a') := by
        simp only [atom,ha,hrow,map_sum,map_mul,hstar]
      rw [eqn,Complex.norm_conj]
      simpa only [ha,Complex.norm_conj] using hhpos (!τ) a'
    · exact hhpos τ mask
  have hsum {ι:Type} (S:Finset ι)(k:ι→ℂ)(w:ι→ℝ)(p:∀ i∈S,‖k i‖≤w i) :
      ‖∑ i∈S,k i‖≤∑ i∈S,w i := (norm_sum_le _ _).trans (sum_le_sum p)
  have cut (r:ℕ)(hr:r∈A)(n:ℕ)(hn:n∈G)(j:ℕ)(hj:j∈U) :
      ‖if hi r n j then 0 else y r n j‖≤4*L*c r n j*E := by
    by_cases hh:hi r n j
    · rw [if_pos hh,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (hc _ _ _)) (sqrt_nonneg _)
    · rw [if_neg hh]
      change ‖∑ σ:Bool,∑ τ:Bool,atom r n j σ τ mask‖≤_
      calc
        _≤∑ σ:Bool,∑ τ:Bool,L*c r n j*E := hsum _ _ _ (fun σ _=>hsum _ _ _ (fun τ _=>hpoint r hr n hn j hj hh σ τ))
        _=_ := by simp only [Fintype.sum_bool]; ring
  change ‖∑ r∈A,∑ n∈G,∑ j∈U,if hi r n j then 0 else y r n j‖≤(4*L)*V*E
  calc
    _≤∑ r∈A,∑ n∈G,∑ j∈U,4*L*c r n j*E := hsum _ _ _ (fun r hr=>
      hsum _ _ _ (fun n hn=>hsum _ _ _ (fun j hj=>cut r hr n hn j hj)))
    _=(4*L)*(∑ r∈A,∑ n∈G,∑ j∈U,c r n j)*E := by simp_rw [← Finset.sum_mul,← Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice' (by positivity)) (sqrt_nonneg _)
end LowSum197
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := LowSum197.signed_cut_bill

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
