import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace BFIBudget192
namespace H1.ShortC2
def bfiCompletedRegularCost (C D R N : ℝ) : ℝ := C*(R+N)*(C+D*R)

def bfiCompletedExceptionalCost (C D R N : ℝ) : ℝ :=
  C^2*D*sqrt ((R+N)*R)*(1+D*R/C)^(1/6:ℝ)

end H1.ShortC2
namespace H1Transfer
open H1.ShortC2
def bfiCompletedBudget (C D R N P F ε : ℝ) : ℝ :=
  let A := bfiCompletedRegularCost C D R N
  let E := bfiCompletedExceptionalCost C D R N
  (1+log (C*(1+P*N+R)))^2*(sqrt (8*A)+sqrt (4*(P*(R+P))^ε*(A+E)))+
    F*sqrt (sqrt (C^3*N^5))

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

theorem bfiCompletedBudget_mono {C D R N P C₀ D₀ R₀ N₀ P₀ F ε : ℝ}
    (hC : 1 ≤ C) (hD : 0 < D) (hR : 0 < R) (hN : 0 < N) (hP : 0 < P)
    (hCC : C ≤ C₀) (hDD : D ≤ D₀) (hRR : R ≤ R₀) (hNN : N ≤ N₀) (hPP : P ≤ P₀)
    (hF : 0 ≤ F) (hε : 0 ≤ ε) :
    bfiCompletedBudget C D R N P F ε ≤ bfiCompletedBudget C₀ D₀ R₀ N₀ P₀ F ε := by
  have hc := zero_lt_one.trans_le hC
  have hc₀ := hc.trans_le hCC
  have hd₀ := hD.trans_le hDD
  have hr₀ := hR.trans_le hRR
  have hn₀ := hN.trans_le hNN
  have hp₀ := hP.trans_le hPP
  obtain ⟨ha,he⟩ := bfi_completed_costs_mono hc hD hR hN hCC hDD hRR hNN
  have hLog₀ : 1 ≤ C*(1+P*N+R) := by
    exact hC.trans (le_mul_of_one_le_right hc.le (by nlinarith only [mul_nonneg hP.le hN.le,hR.le]))
  have hLog : log (C*(1+P*N+R)) ≤ log (C₀*(1+P₀*N₀+R₀)) := by
    apply log_le_log (by positivity)
    gcongr
  have hLogPos : 0 ≤ log (C*(1+P*N+R)) := log_nonneg hLog₀
  have hCosts : 0 ≤ bfiCompletedRegularCost C D R N + bfiCompletedExceptionalCost C D R N := by
    unfold bfiCompletedRegularCost bfiCompletedExceptionalCost
    positivity
  unfold bfiCompletedBudget
  dsimp only
  gcongr

end H1Transfer
namespace H1Transfer
open H1.ShortC2
theorem bfi_completion_cutoffs_le {x C : ℝ} (hx : 2 ≤ x) (hC₀ : 0 ≤ C) (hC : C ≤ x^2)
    {R N : ℕ} (hR : (R:ℝ) ≤ x^2) (hN : (N:ℝ) ≤ x^2) :
    let J := ⌈x^4⌉₊
    let K := ⌈8388608*((J:ℝ)+N)^2*C*R⌉₊
    x^4 ≤ (J:ℝ) ∧ (J:ℝ) ≤ x^5 ∧ (K:ℝ) ≤ x^40 := by
  intro J K
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hRound (a : ℝ) (ha : 1 ≤ a) : (⌈a⌉₊:ℝ) ≤ a*x := calc
    _ ≤ a+1 := (Nat.ceil_lt_add_one (zero_le_one.trans ha)).le
    _ ≤ a*2 := by linarith only [ha]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (zero_le_one.trans ha)
  have hJ : (J:ℝ) ≤ x^5 := by simpa only [J,pow_succ] using hRound (x^4) (one_le_pow₀ hx₁)
  refine ⟨Nat.le_ceil _,hJ,?_⟩
  have hJN : (J:ℝ)+N ≤ x^6 := calc
    _ ≤ x^5+x^5 := add_le_add hJ (hN.trans (pow_le_pow_right₀ hx₁ (by decide : 2 ≤ (5:ℕ))))
    _ = x^5*2 := by ring
    _ ≤ x^5*x := mul_le_mul_of_nonneg_left hx (pow_nonneg hx₀ _)
    _ = _ := by ring
  have hConst : (8388608:ℝ) ≤ x^23 := by
    simpa only [show (2:ℝ)^23 = 8388608 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 23
  let U := (8388608:ℝ)*((J:ℝ)+N)^2*C*R
  have hU₀ : 0 ≤ U := by dsimp only [U]; positivity
  have hU : U ≤ x^39 := calc
    _ ≤ x^23*(x^6)^2*x^2*x^2 := by dsimp only [U]; gcongr
    _ = _ := by ring
  calc
    (K:ℝ) ≤ U+1 := (Nat.ceil_lt_add_one hU₀).le
    _ ≤ x^39+x^39 := add_le_add hU (one_le_pow₀ hx₁)
    _ = x^39*2 := by ring
    _ ≤ x^39*x := mul_le_mul_of_nonneg_left hx (pow_nonneg hx₀ _)
    _ = _ := by ring

private theorem bfi_nat_log_two_le {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 0 < M)
    (hMx : (M:ℝ) ≤ x^3) :
    (Nat.log 2 M:ℝ) ≤ (3/log 2)*log x := by
  have hp : (2:ℝ)^Nat.log 2 M ≤ (M:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
  have h := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^Nat.log 2 M) (hp.trans hMx)
  rw [log_pow,log_pow] at h
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hl).2 h

theorem bfi_completion_dyadic_count_le {x C : ℝ} (hx : 2 ≤ x) (hC₀ : 1 ≤ C) (hC : C ≤ x^2)
    {R N : ℕ} (hR₀ : 0 < R) (hN₀ : 0 < N) (hR : (R:ℝ) ≤ x^2) (hN : (N:ℝ) ≤ x^2) :
    ((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*(((Nat.log 2 ⌈C⌉₊+1:ℕ):ℝ)+4/3) ≤
      (3/log 2+3)^3*(1+log x)^3 := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hpow : x^2 ≤ x^3 := pow_le_pow_right₀ hx₁ (by decide : 2 ≤ (3:ℕ))
  have hCeil : (⌈C⌉₊:ℝ) ≤ x^3 := calc
    _ ≤ C+1 := (Nat.ceil_lt_add_one (zero_le_one.trans hC₀)).le
    _ ≤ x^2+x^2 := add_le_add hC (one_le_pow₀ hx₁)
    _ = x^2*2 := by ring
    _ ≤ x^2*x := mul_le_mul_of_nonneg_left hx (pow_nonneg hx₀ _)
    _ = _ := by ring
  have hCeil₀ : 0 < ⌈C⌉₊ := by
    have h : (1:ℝ) ≤ (⌈C⌉₊:ℝ) := hC₀.trans (Nat.le_ceil C)
    exact_mod_cast h
  have hr := bfi_nat_log_two_le hx₁ hR₀ (hR.trans hpow)
  have hn := bfi_nat_log_two_le hx₁ hN₀ (hN.trans hpow)
  have hc := bfi_nat_log_two_le hx₁ hCeil₀ hCeil
  have hlog : 0 ≤ log x := log_nonneg hx₁
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  let a := 3/log (2:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let S := (a+3)*(1+log x)
  have hEnd : a*log x+7/3 ≤ S := by dsimp only [S]; nlinarith only [ha,hlog]
  have hr' : ((Nat.log 2 R+1:ℕ):ℝ) ≤ S := by rw [Nat.cast_add,Nat.cast_one]; linarith only [hr,hEnd]
  have hn' : ((Nat.log 2 N+1:ℕ):ℝ) ≤ S := by rw [Nat.cast_add,Nat.cast_one]; linarith only [hn,hEnd]
  have hc' : ((Nat.log 2 ⌈C⌉₊+1:ℕ):ℝ)+4/3 ≤ S := by rw [Nat.cast_add,Nat.cast_one]; linarith only [hc,hEnd]
  calc
    _ ≤ S*S*S := mul_le_mul (mul_le_mul hr' hn' (by positivity) (by dsimp only [S]; positivity)) hc'
      (by positivity) (by dsimp only [S]; positivity)
    _ = _ := by dsimp only [S,a]; ring

end H1Transfer
namespace H1Transfer
open H1.ShortC2
def bfiRegularExponent (c d r ℓ : ℝ) : ℝ := c+max r ℓ+max c (d+r)

def bfiExceptionalExponent (c d r ℓ : ℝ) : ℝ :=
  2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6

def bfiZeroExponent (d r ℓ : ℝ) : ℝ := d+(r+ℓ)/2

def bfiRadialExponent (c ℓ : ℝ) : ℝ := (3*c+5*ℓ)/4

private theorem bfi_sum_powers_le {x : ℝ} (hx : 1 ≤ x) (a b : ℝ) :
    x^a+x^b ≤ 2*x^(max a b) := by
  linarith only [rpow_le_rpow_of_exponent_le hx (le_max_left a b),
    rpow_le_rpow_of_exponent_le hx (le_max_right a b)]

theorem bfi_completed_regular_at_powers {x : ℝ} (hx : 1 ≤ x) (c d r ℓ : ℝ) :
    bfiCompletedRegularCost (x^c) (x^d) (x^r) (x^ℓ) ≤ 4*x^(bfiRegularExponent c d r ℓ) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  unfold bfiCompletedRegularCost bfiRegularExponent
  rw [← rpow_add hp]
  calc
    _ ≤ x^c*(2*x^(max r ℓ))*(2*x^(max c (d+r))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (bfi_sum_powers_le hx r ℓ) (rpow_nonneg hp.le _)
      · exact bfi_sum_powers_le hx c (d+r)
      · positivity
      · positivity
    _ = _ := by
      rw [rpow_add hp,rpow_add hp]
      ring

theorem bfi_completed_exceptional_at_powers {x : ℝ} (hx : 1 ≤ x) (c d r ℓ : ℝ) :
    bfiCompletedExceptionalCost (x^c) (x^d) (x^r) (x^ℓ) ≤ 4*x^(bfiExceptionalExponent c d r ℓ) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  let e := (max r ℓ+r)/2
  let f := max 0 (d+r-c)/6
  have hS : sqrt ((x^r+x^ℓ)*x^r) ≤ 2*x^e := by
    have h₀ : (x^r+x^ℓ)*x^r ≤ 2*x^(max r ℓ+r) := by
      rw [rpow_add hp,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bfi_sum_powers_le hx r ℓ) (by positivity)
    refine (sqrt_le_sqrt h₀).trans ?_
    have h₂ : sqrt (2:ℝ) ≤ 2 := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).1
      rw [sq_sqrt (by norm_num)]
      norm_num
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_eq_rpow (x^(max r ℓ+r)),← rpow_mul hp.le]
    rw [show (max r ℓ+r)*(1/2:ℝ) = e by dsimp only [e]; ring]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hF : (1+x^d*x^r/x^c)^(1/6:ℝ) ≤ 2*x^f := by
    rw [← rpow_add hp,← rpow_sub hp,
      show 1+x^(d+r-c) = x^(0:ℝ)+x^(d+r-c) by rw [rpow_zero]]
    have h := rpow_le_rpow (by positivity : 0 ≤ x^(0:ℝ)+x^(d+r-c))
      (bfi_sum_powers_le hx 0 (d+r-c)) (by norm_num : (0:ℝ) ≤ 1/6)
    refine h.trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← rpow_mul hp.le]
    rw [show max 0 (d+r-c)*(1/6:ℝ) = f by dsimp only [f]; ring]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/6:ℝ) ≤ 1)).trans_eq (rpow_one _)) (by positivity)
  unfold bfiCompletedExceptionalCost
  calc
    _ ≤ (x^c)^2*x^d*(2*x^e)*(2*x^f) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hF (by positivity) (by positivity)
    _ = 4*x^(bfiExceptionalExponent c d r ℓ) := by
      have he : x^(bfiExceptionalExponent c d r ℓ) = ((x^c)^2*x^d)*x^e*x^f := by
        change x^(2*c+d+e+f) = _
        rw [rpow_add hp,rpow_add hp,rpow_add hp,mul_comm 2 c,rpow_mul hp.le,rpow_two]
      rw [he]
      ring

theorem bfi_completed_zero_at_powers {x : ℝ} (hx : 0 < x) (d r ℓ : ℝ) :
    x^d*sqrt (x^r*x^ℓ) = x^(bfiZeroExponent d r ℓ) := by
  unfold bfiZeroExponent
  rw [← rpow_add hx,sqrt_eq_rpow,← rpow_mul hx.le,rpow_add hx]
  congr 1
  congr 1
  ring

theorem bfi_completed_radial_at_powers {x : ℝ} (hx : 0 < x) (c ℓ : ℝ) :
    sqrt (sqrt ((x^c)^3*(x^ℓ)^5)) = x^(bfiRadialExponent c ℓ) := by
  unfold bfiRadialExponent
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_natCast (x^c) 3,← rpow_natCast (x^ℓ) 5,
    ← rpow_mul hx.le,← rpow_mul hx.le,← rpow_add hx,← rpow_mul hx.le,← rpow_mul hx.le]
  push_cast
  congr 1
  ring

end H1Transfer
namespace H1Transfer
open H1.ShortC2
private theorem sqrt_le_two_mul_rpow_half {x a e : ℝ} (hx : 0 < x) (h : a ≤ 4*x^e) :
    sqrt a ≤ 2*x^(e/2) := by
  refine (sqrt_le_sqrt h).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),sqrt_eq_rpow (x^e),← rpow_mul hx.le]
  rw [show sqrt 4 = 2 by norm_num,show e*(1/2:ℝ) = e/2 by ring]

theorem bfi_completed_budget_at_powers {x F ε : ℝ} (hx : 1 ≤ x)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (c d r ℓ p : ℝ) :
    let a := bfiRegularExponent c d r ℓ/2
    let e := bfiExceptionalExponent c d r ℓ/2
    let s := (p+max r p)*ε/2
    bfiCompletedBudget (x^c) (x^d) (x^r) (x^ℓ) (x^p) F ε ≤
      (1+log (x^c*(1+x^p*x^ℓ+x^r)))^2*
        (6*x^a+8*(x^(s+a)+x^(s+e)))+F*x^(bfiRadialExponent c ℓ) := by
  intro a e s
  have hx₀ := zero_lt_one.trans_le hx
  let A := bfiCompletedRegularCost (x^c) (x^d) (x^r) (x^ℓ)
  let E := bfiCompletedExceptionalCost (x^c) (x^d) (x^r) (x^ℓ)
  have hA : 0 ≤ A := by dsimp only [A,bfiCompletedRegularCost]; positivity
  have hE : 0 ≤ E := by dsimp only [E,bfiCompletedExceptionalCost]; positivity
  have hOrd : sqrt A ≤ 2*x^a := sqrt_le_two_mul_rpow_half hx₀ (bfi_completed_regular_at_powers hx c d r ℓ)
  have hExc : sqrt E ≤ 2*x^e := sqrt_le_two_mul_rpow_half hx₀ (bfi_completed_exceptional_at_powers hx c d r ℓ)
  have h₈ : sqrt (8*A) ≤ 6*x^a := by
    have h : sqrt (8:ℝ) ≤ 3 := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).1
      rw [sq_sqrt (by norm_num)]
      norm_num
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    exact (mul_le_mul h hOrd (sqrt_nonneg _) (by norm_num)).trans_eq (by ring)
  let P := (x^p*(x^r+x^p))^ε
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hPS : sqrt P ≤ 2*x^s := by
    have hSum : x^r+x^p ≤ 2*x^(max r p) := by
      linarith only [rpow_le_rpow_of_exponent_le hx (le_max_left r p),rpow_le_rpow_of_exponent_le hx (le_max_right r p)]
    have hBase : x^p*(x^r+x^p) ≤ 2*x^(p+max r p) := by
      rw [rpow_add hx₀]
      exact (mul_le_mul_of_nonneg_left hSum (rpow_nonneg hx₀.le _)).trans_eq (by ring)
    have h₂ : (2:ℝ)^ε ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hε₁).trans_eq (rpow_one _)
    have hB : P ≤ 4*x^((p+max r p)*ε) := by
      refine (rpow_le_rpow (by positivity) hBase hε₀).trans ?_
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← rpow_mul hx₀.le]
      exact mul_le_mul_of_nonneg_right (h₂.trans (by norm_num)) (by positivity)
    exact sqrt_le_two_mul_rpow_half hx₀ hB
  have hAE : sqrt (A+E) ≤ 2*x^a+2*x^e := by
    have hSum : sqrt (A+E) ≤ sqrt A+sqrt E := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1
      rw [sq_sqrt (add_nonneg hA hE)]
      nlinarith only [sq_sqrt hA,sq_sqrt hE,mul_nonneg (sqrt_nonneg A) (sqrt_nonneg E)]
    exact hSum.trans (add_le_add hOrd hExc)
  have hLarge : sqrt (4*P*(A+E)) ≤ 8*(x^(s+a)+x^(s+e)) := by
    rw [sqrt_mul (by positivity : (0:ℝ) ≤ 4*P),sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show sqrt 4 = 2 by norm_num,rpow_add hx₀,rpow_add hx₀]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hPS (by norm_num : (0:ℝ) ≤ 2)) hAE
      (sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  unfold bfiCompletedBudget
  dsimp only
  rw [bfi_completed_radial_at_powers hx₀]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₈ hLarge) (sq_nonneg _)) le_rfl

end H1Transfer
namespace H1Transfer
open H1.ShortC2
def bfiCompletionExponent (c d r ℓ : ℝ) : ℝ :=
  max (max (bfiRegularExponent c d r ℓ/2) (bfiExceptionalExponent c d r ℓ/2))
    (max (bfiZeroExponent d r ℓ) (bfiRadialExponent c ℓ))

private theorem bfi_le_sq_of_le_rpow {x A a : ℝ} (hx : 1 ≤ x) (ha : a ≤ 2) (h : A ≤ x^a) : A ≤ x^2 :=
  h.trans (by simpa only [rpow_two] using rpow_le_rpow_of_exponent_le hx ha)

private theorem bfi_nat_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (a : ℝ) :
    (x^n)^a = x^((n:ℝ)*a) := by rw [rpow_mul hx,rpow_natCast]

theorem bfi_completed_budget_power_le {x F ε B : ℝ} (hx : 2 ≤ x)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hB : 1 ≤ B) (hF : F ≤ B*x^(80*ε))
    {c d r ℓ : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 2) (hr : r ≤ 2) (hℓ : ℓ ≤ 2) :
    bfiCompletedBudget (x^c) (x^d) (x^r) (x^ℓ) (x^5) F ε ≤
      2663*B*(1+log x)^2*x^(bfiCompletionExponent c d r ℓ+80*ε) := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  let A := bfiRegularExponent c d r ℓ/2
  let E := bfiExceptionalExponent c d r ℓ/2
  let ν := bfiCompletionExponent c d r ℓ
  let P := x^(ν+80*ε)
  let L := 1+log x
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [log_nonneg hx₁]
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  have hA : A ≤ ν := (le_max_left A E).trans (le_max_left _ _)
  have hE : E ≤ ν := (le_max_right A E).trans (le_max_left _ _)
  have hPA : x^A ≤ P := rpow_le_rpow_of_exponent_le hx₁
    (hA.trans (le_add_of_nonneg_right (by positivity)))
  have hShift : (5+max r 5)*ε/2 ≤ 80*ε := by
    rw [max_eq_right (by linarith only [hr])]
    linarith only [hε₀]
  have hPE (u : ℝ) (hu : u ≤ ν) : x^((5+max r 5)*ε/2+u) ≤ P :=
    rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hShift,hu])
  have hRad : F*x^(bfiRadialExponent c ℓ) ≤ B*P := calc
    _ ≤ (B*x^(80*ε))*x^(bfiRadialExponent c ℓ) := mul_le_mul_of_nonneg_right hF (rpow_nonneg hx₀.le _)
    _ = B*x^(80*ε+bfiRadialExponent c ℓ) := by rw [rpow_add hx₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx₁ (by
      have h : bfiRadialExponent c ℓ ≤ ν := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [h])) (zero_le_one.trans hB)
  have hLog : 1+log (x^c*(1+x^5*x^ℓ+x^r)) ≤ 11*L := by
    have h₁ : x^5*x^ℓ ≤ x^7 := by
      rw [← rpow_natCast x 5,← rpow_add hx₀,← rpow_natCast x 7]
      exact rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hℓ])
    have h₂ : x^r ≤ x^7 := by
      rw [← rpow_natCast x 7]
      exact rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hr])
    have h₃ : (3:ℝ) ≤ x^2 := by nlinarith only [hx,sq_nonneg (x-2)]
    have h₇ : 1 ≤ x^7 := one_le_pow₀ hx₁
    have hInside : 1+x^5*x^ℓ+x^r ≤ 3*x^7 := by linarith only [h₁,h₂,h₇]
    have hArg : x^c*(1+x^5*x^ℓ+x^r) ≤ x^11 := calc
      _ ≤ x^2*(3*x^7) := mul_le_mul (bfi_le_sq_of_le_rpow hx₁ hc le_rfl) hInside (by positivity) (by positivity)
      _ ≤ x^2*(x^2*x^7) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity)
      _ = _ := by ring
    have hh := log_le_log (by positivity) hArg
    rw [log_pow] at hh
    norm_num at hh
    dsimp only [L]
    linarith only [hh]
  have hLog₀ : 0 ≤ 1+log (x^c*(1+x^5*x^ℓ+x^r)) := by
    have hTerm : 1 ≤ x^c := by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hx₁ hc₀
    have hInside : 1 ≤ 1+x^5*x^ℓ+x^r := by linarith only [show 0 ≤ x^5*x^ℓ by positivity,rpow_nonneg hx₀.le r]
    have hArg : 1 ≤ x^c*(1+x^5*x^ℓ+x^r) := hTerm.trans (le_mul_of_one_le_right (by positivity) hInside)
    linarith only [log_nonneg hArg]
  have hOrd := bfi_completed_budget_at_powers (F := F) hx₁ hε₀ hε₁ c d r ℓ 5
  rw [show x^(5:ℝ) = x^5 by exact rpow_natCast x 5] at hOrd
  refine hOrd.trans ?_
  calc
    _ ≤ (11*L)^2*(22*P)+B*P := by
      apply add_le_add _ hRad
      apply mul_le_mul (pow_le_pow_left₀ hLog₀ hLog 2) _ (by positivity) (sq_nonneg _)
      nlinarith only [hPA,hPE A hA,hPE E hE]
    _ = (2662*L^2+B)*P := by ring
    _ ≤ 2663*B*L^2*P := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx₀.le _)
      have h₁ := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 2662*L^2)
      have h₂ := mul_le_mul_of_nonneg_left hL₂ (zero_le_one.trans hB)
      nlinarith only [h₁,h₂]

theorem bfi_completion_tail_power {x C D : ℝ} (hx : 2 ≤ x) (hC : 0 < C) (hCx : C ≤ x^2) (hD : 1 ≤ D)
    {R N J : ℕ} (hRx : (R:ℝ) ≤ x^2) (hNx : (N:ℝ) ≤ x^2) (hJ : x^4 ≤ (J:ℝ)) :
    (C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N)) ≤
      (3^8*sqrt 2)*x^(-10:ℝ) := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hDen : x^2/3 ≤ 1+(D/(3*C))*(J:ℝ) := calc
    _ = x^4/(3*x^2) := by field_simp
    _ ≤ x^4/(3*C) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hCx (by norm_num))
    _ ≤ (J:ℝ)/(3*C) := div_le_div_of_nonneg_right hJ (by positivity)
    _ ≤ (D/(3*C))*(J:ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg J) hD) (by positivity)
    _ ≤ _ := by linarith only
  have hCpow : C^2 ≤ (x^2)^2 := pow_le_pow_left₀ hC.le hCx 2
  have hFrac : C^2/(1+(D/(3*C))*(J:ℝ))^8 ≤ (x^2)^2/(x^2/3)^8 := calc
    _ ≤ (x^2)^2/(1+(D/(3*C))*(J:ℝ))^8 := div_le_div_of_nonneg_right hCpow (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hDen 8)
  have hS : sqrt (2*((R:ℝ)*N)) ≤ sqrt 2*x^2 := calc
    _ ≤ sqrt (2*(x^2)^2) := sqrt_le_sqrt (by rw [pow_two (x^2)]; gcongr)
    _ = _ := by rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_sq (sq_nonneg x)]
  calc
    _ ≤ ((x^2)^2/(x^2/3)^8)*(sqrt 2*x^2) := mul_le_mul hFrac hS (sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [rpow_neg hx₀.le,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,rpow_natCast]
      field_simp
      <;> ring

theorem bfi_completion_three_costs_power_le (z:ℝ) (hz:0≤z) :
    ∃ A > (0:ℝ), ∀ {x C D ε B c d r ℓ : ℝ}, 2 ≤ x → 1 ≤ C → 1 ≤ D →
      0 ≤ ε → ε ≤ 1 → 1 ≤ B →
      c ∈ Set.Icc 0 2 → d ∈ Set.Icc 0 2 → r ∈ Set.Icc 0 2 → ℓ ∈ Set.Icc 0 2 →
      C ≤ x^c → D ≤ x^d → ∀ {R N : ℕ}, 0 < R → 0 < N → (R:ℝ) ≤ x^r → (N:ℝ) ≤ x^ℓ →
      let J := ⌈x^4⌉₊
      let K := ⌈8388608*((J:ℝ)+N)^2*C*R⌉₊
      let F := B*(K:ℝ)^(2*ε)
      let G := B*(N:ℝ)^ε
      let j := Nat.log 2 ⌈C⌉₊+1
      let V := ((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*
        bfiCompletedBudget C D R N J F ε
      let Z := (z)*G*(D*sqrt ((R:ℝ)*N))
      let E := (C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N))
      Z+V+E ≤ A*B*(1+log x)^5*x^(bfiCompletionExponent c d r ℓ+80*ε) := by
  let CLog := (3/log (2:ℝ)+3)^3
  let CZero := z
  let CTail := 3^8*sqrt 2
  let A := CZero+2663*CLog+CTail
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  refine ⟨A,by dsimp only [A,CLog,CZero,CTail]; positivity,?_⟩
  intro x C D ε B c d r ℓ hx hC hD hε₀ hε₁ hB hc hd hr hℓ hCx hDx R N hR hN hRx hNx J K F G j V Z E
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hC₀ := zero_lt_one.trans_le hC
  have hD₀ := zero_lt_one.trans_le hD
  have hCx₂ := bfi_le_sq_of_le_rpow hx₁ hc.2 hCx
  have hRx₂ := bfi_le_sq_of_le_rpow hx₁ hr.2 hRx
  have hNx₂ := bfi_le_sq_of_le_rpow hx₁ hℓ.2 hNx
  obtain ⟨hJLower,hJUpper,hKUpper⟩ := bfi_completion_cutoffs_le hx hC₀.le hCx₂ hRx₂ hNx₂
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  have hF : F ≤ B*x^(80*ε) := calc
    _ ≤ B*(x^40)^(2*ε) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Nat.cast_nonneg _) hKUpper (by positivity)) (zero_le_one.trans hB)
    _ = _ := by
      rw [bfi_nat_pow_rpow hx₀.le,show ((40:ℕ):ℝ)*(2*ε) = 80*ε by push_cast; ring]
  have hG : G ≤ B*x^(2*ε) := calc
    _ ≤ B*(x^2)^ε := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Nat.cast_nonneg _) hNx₂ hε₀) (zero_le_one.trans hB)
    _ = _ := by rw [bfi_nat_pow_rpow hx₀.le]; norm_num
  let ν := bfiCompletionExponent c d r ℓ
  let P := x^(ν+80*ε)
  let L := 1+log x
  have hνZ : bfiZeroExponent d r ℓ ≤ ν := (le_max_left _ _).trans (le_max_right _ _)
  have hν₀ : 0 ≤ ν := (show 0 ≤ bfiZeroExponent d r ℓ by
    unfold bfiZeroExponent
    linarith only [hd.1,hr.1,hℓ.1]).trans hνZ
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [log_nonneg hx₁]
  have hL₅ : 1 ≤ L^5 := one_le_pow₀ hL
  have hV₀ : 0 ≤ bfiCompletedBudget C D R N J F ε := by unfold bfiCompletedBudget; positivity
  have hVpow : bfiCompletedBudget C D R N J F ε ≤ 2663*B*L^2*P :=
    (bfiCompletedBudget_mono hC hD₀ (Nat.cast_pos.2 hR) (Nat.cast_pos.2 hN)
      ((pow_pos hx₀ 4).trans_le hJLower) hCx hDx hRx hNx hJUpper hF₀ hε₀).trans
      (bfi_completed_budget_power_le hx hε₀ hε₁ hB hF hc.1 hc.2 hr.2 hℓ.2)
  have hV : V ≤ (2663*CLog)*B*L^5*P := calc
    _ ≤ (CLog*L^3)*(2663*B*L^2*P) := mul_le_mul
      (bfi_completion_dyadic_count_le hx hC hCx₂ hR hN hRx₂ hNx₂) hVpow hV₀
      (by dsimp only [CLog,L]; positivity)
    _ = _ := by ring
  have hZero : D*sqrt ((R:ℝ)*N) ≤ x^(bfiZeroExponent d r ℓ) := by
    rw [← bfi_completed_zero_at_powers hx₀]
    exact mul_le_mul hDx (sqrt_le_sqrt (mul_le_mul hRx hNx (Nat.cast_nonneg _) (by positivity)))
      (sqrt_nonneg _) (by positivity)
  have hZ : Z ≤ CZero*B*L^5*P := calc
    _ ≤ CZero*(B*x^(2*ε))*x^(bfiZeroExponent d r ℓ) := mul_le_mul
      (mul_le_mul_of_nonneg_left hG (by dsimp only [CZero]; positivity)) hZero (by positivity)
      (by dsimp only [CZero]; positivity)
    _ = (CZero*B)*x^(2*ε+bfiZeroExponent d r ℓ) := by rw [rpow_add hx₀]; ring
    _ ≤ (CZero*B)*P := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hνZ,hε₀])) (by dsimp only [CZero]; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by dsimp only [CZero]; positivity) hL₅) (by positivity)
  have hE : E ≤ CTail*B*L^5*P := calc
    _ ≤ CTail*x^(-10:ℝ) := bfi_completion_tail_power hx hC₀ hCx₂ hD hRx₂ hNx₂ hJLower
    _ ≤ CTail*P := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hν₀,hε₀]))
      (by dsimp only [CTail]; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right (by dsimp only [CTail]; positivity) hB).trans
        (le_mul_of_one_le_right (by dsimp only [CTail]; positivity) hL₅)) (by positivity)
  exact (add_le_add (add_le_add hZ hV) hE).trans_eq (by dsimp only [A]; ring)

end H1Transfer
theorem checkedScaleBudget192 :
  ∀ z:ℝ,0≤z→∃ A>0,∀ x C D B c d r ℓ:ℝ,2≤x→1≤C→1≤D→1≤B→
  c∈Set.Icc 0 2→d∈Set.Icc 0 2 → r∈Set.Icc 0 2→ℓ∈Set.Icc 0 2→
  C≤x^c→D≤x^d→∀ R N:ℕ,0<R→0<N→(R:ℝ)≤x^r→(N:ℝ)≤x^ℓ→
  let J:=⌈x^4⌉₊;
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=B*(K:ℝ)^(2*e);let G:=B*(N:ℝ)^e;
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let Z:=z*G*(D*sqrt ((R:ℝ)*N));
  let E:=(C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N));
  let ν:=max (max ((c+max r ℓ+max c (d+r))/2)
  ((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4));
  Z+V+E≤A*B*(1+log x)^5*x^(ν+80*e) := by
  intro z hz
  obtain ⟨A,hA,h⟩ := H1Transfer.bfi_completion_three_costs_power_le z hz
  refine ⟨A,hA,?_⟩
  intro x C D B c d r ℓ hx hC hD hB hc hd hr hℓ hCx hDx R N hR hN hRx hNx
  exact h (ε:=1/1000000) hx hC hD (by norm_num) (by norm_num) hB hc hd hr hℓ hCx hDx hR hN hRx hNx
end BFIBudget192
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := BFIBudget192.checkedScaleBudget192
