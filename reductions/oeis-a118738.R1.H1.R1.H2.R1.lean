import OMAReductions.R_oeis_a118738_R1_H1_R1
import Mathlib

/-!
# Carry counts for multiplication by five

Reduction oeis-a118738.R1.H1.R1.H2.R1 of the upper bound in OEIS A118738.
Credit: @Kevinzhou123160
Source: https://oeis.org/A118738 and the parent reduction by @walterreade.

Write A(n) for the binary weight of x = 5^n and B(n) for the number of
carries in x + 4*x. Kummer gives the two binomial valuations below and
B(n) + A(n+1) = 2*A(n). H1 rules out arbitrarily long runs of high carry
counts. H2 rules out a linear drop in weight immediately after a high row.
Neither test uses an exceptional set of exponents.
-/

namespace OMA.R_oeis_a118738_R1_H1_R1_H2_R1

open Filter Real

/-- At each tolerance, every sufficiently late interval of a fixed
length contains at least one row with few enough carries. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ i : ℕ, i ≤ m ∧
      (padicValNat 2 (Nat.choose (5^(n+i+1)) (5^(n+i))) : ℝ) ≤
        (logb 4 5 + d) * (n+i : ℕ)

/-- For a single x = 5^n, the excess of the central valuation over
the threshold and the excess of the other valuation over the central
one cannot both be a positive proportion of n. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
    let x := 5^n
    let a : ℝ := padicValNat 2 (Nat.choose (2*x) x)
    let b : ℝ := padicValNat 2 (Nat.choose (5*x) x)
    min (a - logb 4 5 * n) (b - a) ≤ d * n

lemma factorial_balance (x : ℕ) :
    padicValNat 2 x.factorial + (Nat.digits 2 x).sum = x := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) x
  norm_num at h
  rw [h, Nat.sub_add_cancel (Nat.digit_sum_le 2 x)]

lemma binary_carries (x y : ℕ) :
    padicValNat 2 (Nat.choose (y+x) x) + (Nat.digits 2 (y+x)).sum =
    (Nat.digits 2 y).sum + (Nat.digits 2 x).sum := by
  have hp := (Nat.choose_pos (Nat.le_add_left x y)).ne'
  have h := congrArg (padicValNat 2) (Nat.add_choose_mul_factorial_mul_factorial y x)
  rw [padicValNat.mul (mul_ne_zero hp (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul hp (Nat.factorial_ne_zero _)] at h
  have h1 := factorial_balance x
  have h2 := factorial_balance y
  have h3 := factorial_balance (y+x)
  omega

lemma shift_weight (x k : ℕ) (hx : 0 < x) :
    (Nat.digits 2 (2^k*x)).sum = (Nat.digits 2 x).sum := by
  rw [Nat.digits_base_pow_mul (by decide : 1 < 2) hx]
  simp

lemma central (n : ℕ) :
    padicValNat 2 (Nat.choose (2*5^n) (5^n)) = OMA.S_oeis_a118738.a n := by
  have h := binary_carries (5^n) (5^n)
  rw [← two_mul (5^n)] at h
  have e := shift_weight (5^n) 1 (by positivity)
  rw [pow_one] at e
  unfold OMA.S_oeis_a118738.a
  omega

lemma carry_step (n : ℕ) :
    padicValNat 2 (Nat.choose (5^(n+1)) (5^n)) + OMA.S_oeis_a118738.a (n+1) =
      2 * OMA.S_oeis_a118738.a n := by
  have h := binary_carries (5^n) (2^2 * 5^n)
  rw [shift_weight _ _ (by positivity),
      show 2^2 * 5^n + 5^n = 5^(n+1) by ring] at h
  simpa only [OMA.S_oeis_a118738.a, two_mul] using h

lemma weight_le {n : ℕ} (hn : 0 < n) : OMA.S_oeis_a118738.a n ≤ 3*n := by
  let w := Nat.digits 2 (5^n)
  have hs : w.sum ≤ w.length := by
    have h := List.sum_le_card_nsmul w 1 (fun x hx =>
      Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hx))
    simpa using h
  refine hs.trans ?_
  unfold w
  rw [Nat.length_digits 2 _ (by decide) (by positivity)]
  have h : 5^n < 2^(3*n) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  exact Nat.succ_le_of_lt (lt_of_not_ge (fun e =>
    not_lt_of_ge ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity : 5^n ≠ 0)).mp e) h))

lemma absorb (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, x ≤ d * n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x/d)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp (hN.le.trans (by exact_mod_cast hn))

/-- Propagate a bound back a bounded number of rows, with arbitrarily
small linear loss. The bound need only hold at one of the future rows. -/
lemma propagate {s : ℕ → ℝ} {c : ℝ}
    (reg : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      min (s n - c*n) (s n - s (n+1)) ≤ d*n)
    (m : ℕ) {b : ℝ} (hb : 0 ≤ b) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (∃ i : ℕ, i ≤ m ∧ s (n+i) ≤ (c+b)*(n+i : ℕ)) →
      s n ≤ (c+b+d)*n := by
  induction m generalizing d with
  | zero =>
    filter_upwards with n
    rintro ⟨i,hi,h⟩
    rw [show i = 0 by omega, Nat.add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  | succ m ih =>
    have h4 : 0 < d/4 := by positivity
    have hstep := (tendsto_add_atTop_nat 1).eventually (ih h4)
    filter_upwards [reg _ h4, hstep, absorb (c+b+d/4) h4] with n hr hs hx
    rintro ⟨i,hi,h⟩
    cases i with
    | zero =>
      rw [Nat.add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    | succ i =>
      rw [show n+(i+1) = n+1+i by omega] at h
      have t := hs ⟨i,by omega,h⟩
      simp only [Nat.cast_add,Nat.cast_one] at t
      have hdn : 0 ≤ d * (n:ℝ) := by positivity
      have hbn : 0 ≤ b * (n:ℝ) := by positivity
      rcases min_le_iff.mp hr with u | u <;> linarith only [u,t,hx,hdn,hbn]

/-- A bounded gap to a low carry count divides any eventual excess bound
by two, up to a freely chosen error. -/
lemma improve {s r : ℕ → ℝ} {c : ℝ}
    (step : ∀ n, r n + s (n+1) = 2 * s n)
    (gaps : ∀ d : ℝ, 0 < d → ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ i : ℕ, i ≤ m ∧ r (n+i) ≤ (c+d)*(n+i : ℕ))
    (reg : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      min (s n - c*n) (s n - s (n+1)) ≤ d*n)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (bound : ∀ᶠ n : ℕ in atTop, s n ≤ (c+a)*n) :
    ∀ᶠ n : ℕ in atTop, s n ≤ (c+(a/2+d))*n := by
  have hd2 : 0 < d/2 := by positivity
  obtain ⟨m,hm⟩ := gaps _ hd2
  have low : ∀ᶠ k : ℕ in atTop, r k ≤ (c+d/2)*k → s k ≤ (c+a/2+d/2)*k := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually bound,
      absorb (c+a) hd2] with k h h'
    intro e
    simp only [Nat.cast_add,Nat.cast_one] at h
    linarith only [step k,h,h',e]
  obtain ⟨N,hN⟩ := eventually_atTop.mp low
  filter_upwards [hm, eventually_ge_atTop N,
    propagate reg m (show 0 ≤ a/2+d/2 by positivity) hd2] with n hw hn hp
  obtain ⟨i,hi,hc⟩ := hw
  rw [show c+(a/2+d) = c+(a/2+d/2)+d/2 by ring]
  apply hp
  refine ⟨i,hi,?_⟩
  rw [← add_assoc]
  exact hN (n+i) (by omega) hc

theorem main : H1 → H2 → OMA.R_oeis_a118738_R1_H1_R1.H2 := by
  intro h1 h2 eps he _
  let s : ℕ → ℝ := fun n => OMA.S_oeis_a118738.a n
  let r : ℕ → ℝ := fun n => padicValNat 2 (Nat.choose (5^(n+1)) (5^n))
  let c := logb 4 5
  have hstep : ∀ n, r n + s (n+1) = 2 * s n := by
    intro n
    unfold r s
    exact_mod_cast carry_step n
  have hreg : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      min (s n - c*n) (s n - s (n+1)) ≤ d*n := by
    intro d hd
    filter_upwards [h2 d hd] with n hn
    dsimp only at hn
    rw [central, ← pow_succ' 5 n] at hn
    have e : s n - s (n+1) = r n - s n := by linarith only [hstep n]
    rw [e]
    exact hn
  let U := {a : ℝ | 0 ≤ a ∧ ∀ᶠ n : ℕ in atTop, s n ≤ (c+a)*n}
  have hne : U.Nonempty := by
    refine ⟨3, by norm_num, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hc : 0 ≤ c := logb_nonneg (by norm_num) (by norm_num)
    have hs : s n ≤ 3*(n:ℝ) := by unfold s; exact_mod_cast weight_le hn
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hbd : BddBelow U := ⟨0,fun _ hx => hx.1⟩
  have hq : 0 < eps/4 := by positivity
  obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt hne (show sInf U < sInf U + eps/4 by linarith)
  have hap := ha.1
  have him : a/2 + eps/4 ∈ U :=
    ⟨by positivity, improve hstep h1 hreg hap hq ha.2⟩
  have haeps : a ≤ eps := by linarith only [hlt,csInf_le hbd him]
  filter_upwards [ha.2,eventually_gt_atTop (0:ℕ)] with n hn hpos
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact hn.trans (mul_le_mul_of_nonneg_right (show c+a ≤ c+eps by linarith) (by positivity))

end OMA.R_oeis_a118738_R1_H1_R1_H2_R1
