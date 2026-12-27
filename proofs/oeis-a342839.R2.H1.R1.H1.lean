import OMAReductions.R_oeis_a342839_R2_H1_R1

-- Step oeis-a342839.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a342839.R2.H1.R1
-- Credit: @czm111111
-- H1 := ∀ n : ℕ, 12000000 ≤ n → n ≤ 12001000 → |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t| ≤       (n:ℝ) / (100 * Real.log (2 * (n:ℝ)) ^ 2)

/-!
# Prime-counting error at the start of the analytic range for A342839

Six independent sieves count the primes below 12000002. This one count
suffices on the entire window, using the elementary bound for the increase
of the prime count with modulus 2.

In the coordinate u = log t the derivative of the logarithmic integral
is exp(u) / u. Integrating the exponential polynomial term by term gives
a logarithm plus a polynomial. The mean value theorem controls the error
uniformly, including the short part close to the lower endpoint t = 2.
-/

namespace OMA.PrimeCountWindow
open Finset
open scoped Nat.Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/oeis-a237260.R1.H2.R1.H1.lean#L410-L445 (via LTS Wiki)
-- The geometric mask, packed addition and their auxiliary lemmas are from
-- lines 18–365 of that file. We extend the count to 32-bit fields and
-- segment the sieve, restricting trial divisors by a factorial gcd.

private def geomMask (step count : ℕ) : ℕ :=
  ((1 <<< (step * count)) - 1) / ((1 <<< step) - 1)

private def baseSum (w : ℕ) (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, f j * 2 ^ (w * j)

private def swarMask (w m : ℕ) : ℕ :=
  ((1 <<< w) - 1) * geomMask (2 * w) m

private def swarStep (w m x : ℕ) : ℕ :=
  (x &&& swarMask w m) + ((x >>> w) &&& swarMask w m)

private def firstMult (s d : ℕ) : ℕ :=
  max 2 ((s-1)/d + 1)

private def sieveMask (s M B : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j acc =>
      let d := j + 2
      if d ≤ 59 ∨ d.gcd (Nat.factorial 59) = 1 then
        acc ||| (geomMask d (M / d + 1) <<< (d * firstMult s d - s))
      else acc) B

private def primeMask (s M B : ℕ) : ℕ :=
  let R := (1 <<< M) - 1
  R ^^^ (sieveMask s M B &&& R)

private def swarPopcount (K x : ℕ) : ℕ :=
  let x1 := swarStep 1 (8 * (2 * K)) x
  let x2 := swarStep 2 (4 * (2 * K)) x1
  let x3 := swarStep 4 (2 * (2 * K)) x2
  let x4 := swarStep 8 (2 * K) x3
  let x5 := swarStep 16 K x4
  x5 % 4294967295

private lemma testBit_eq_false_of_lt_two_pow {x w j : ℕ} (hx : x < 2 ^ w) (hj : w ≤ j) :
    x.testBit j = false := by
  have hlt : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  simp

private lemma testBit_two_pow_sub_one (w r : ℕ) :
    (2 ^ w - 1).testBit r = decide (r < w) := by
  by_cases hr : r < w
  · simp only [hr, decide_true]
    have hdiv : (2 ^ w - 1) / 2 ^ r = 2 ^ (w - r) - 1 := by
      have hmul : 2 ^ w = 2 ^ r * 2 ^ (w - r) := by
        rw [← pow_add, Nat.add_sub_of_le hr.le]
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hle : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hr.le
      have heq : 2 ^ w - 1 = 2 ^ r * (2 ^ (w - r) - 1) + (2 ^ r - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hmul]
        omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : 2 ^ r - 1 < 2 ^ r), add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    have h2 : 2 ≤ 2 ^ (w - r) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w - r) := Nat.pow_le_pow_right (by decide) (by omega)
    have heven : 2 ∣ 2 ^ (w - r) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w - r ≠ 0)
      rw [hk, pow_succ']
      exact dvd_mul_right 2 _
    obtain ⟨m, hm⟩ := heven
    rw [hm]
    have : (2 * m - 1) % 2 = 1 := by omega
    simp [this]
  · simp only [hr, decide_false]
    have hlt : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) (by decide)
    exact testBit_eq_false_of_lt_two_pow hlt (by omega)

private lemma baseSum_lt {w : ℕ} {f : ℕ → ℕ} {N : ℕ} (hf : ∀ j < N, f j < 2 ^ w) :
    baseSum w f N < 2 ^ (w * N) := by
  induction N with
  | zero => simp [baseSum]
  | succ N ih =>
    unfold baseSum at ih ⊢
    rw [Finset.sum_range_succ]
    have hprev := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hlast : f N + 1 ≤ 2 ^ w := hf N (Nat.lt_succ_self N)
    calc
      (∑ j ∈ Finset.range N, f j * 2 ^ (w * j)) + f N * 2 ^ (w * N)
        < 2 ^ (w * N) + f N * 2 ^ (w * N) := Nat.add_lt_add_right hprev _
      _ = (f N + 1) * 2 ^ (w * N) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * N) := Nat.mul_le_mul_right _ hlast
      _ = 2 ^ (w * (N + 1)) := by rw [← pow_add, mul_add, mul_one, add_comm]

private lemma testBit_baseSum {w : ℕ} (hw : 0 < w) {f : ℕ → ℕ} {N : ℕ}
    (hf : ∀ j < N, f j < 2 ^ w) (i : ℕ) :
    (baseSum w f N).testBit i = if i / w < N then (f (i / w)).testBit (i % w) else false := by
  induction N with
  | zero => simp [baseSum]
  | succ N ih =>
    have hprev_lt : baseSum w f N < 2 ^ (w * N) :=
      baseSum_lt (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hstep : baseSum w f (N + 1) = 2 ^ (w * N) * f N + baseSum w f N := by
      unfold baseSum
      rw [Finset.sum_range_succ, add_comm, mul_comm]
    rw [hstep, Nat.testBit_two_pow_mul_add (f N) hprev_lt]
    by_cases hlt : i < w * N
    · rw [if_pos hlt]
      have hq : i / w < N := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [mul_comm] using hlt)
      rw [ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), if_pos hq, if_pos (Nat.lt_succ_of_lt hq)]
    · rw [if_neg hlt]
      have hge : w * N ≤ i := Nat.le_of_not_lt hlt
      have hqge : N ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by simpa [mul_comm] using hge)
      by_cases hq : i / w < N + 1
      · rw [if_pos hq]
        have hqeq : i / w = N := by omega
        have hrem : i - w * N = i % w := by
          have hdm := Nat.div_add_mod i w
          rw [hqeq] at hdm
          omega
        rw [hqeq, hrem]
      · rw [if_neg hq]
        have hqgt : N + 1 ≤ i / w := Nat.le_of_not_lt hq
        have hsub : w ≤ i - w * N := by
          have hdm := Nat.div_add_mod i w
          have hmul : w * (N + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w hqgt
          rw [Nat.mul_add, mul_one] at hmul
          omega
        exact testBit_eq_false_of_lt_two_pow (hf N (Nat.lt_succ_self N)) hsub

private lemma geomMask_mul_add_one (step count : ℕ) :
    (2 ^ step - 1) * baseSum step (fun _ => 1) count + 1 = 2 ^ (step * count) := by
  induction count with
  | zero => simp [baseSum]
  | succ k ih =>
    unfold baseSum at ih ⊢
    rw [Finset.sum_range_succ, one_mul, mul_add]
    have h1 : 1 ≤ 2 ^ step := Nat.one_le_two_pow
    have h2 : (2 ^ step - 1) * 2 ^ (step * k) + 2 ^ (step * k) = 2 ^ (step * (k + 1)) := by
      have h3 : (2 ^ step - 1 + 1) * 2 ^ (step * k) = 2 ^ (step * (k + 1)) := by
        rw [Nat.sub_add_cancel h1, ← pow_add, show step + step * k = step * (k + 1) by ring]
      linarith
    omega

private lemma geomMask_eq_baseSum {step : ℕ} (hs : 0 < step) (count : ℕ) :
    geomMask step count = baseSum step (fun _ => 1) count := by
  unfold geomMask
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  have hmul := geomMask_mul_add_one step count
  have hpos : 0 < 2 ^ step - 1 := by
    have : 2 ≤ 2 ^ step := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ step := Nat.pow_le_pow_right (by decide) hs
    omega
  have hsub : 2 ^ (step * count) - 1 = (2 ^ step - 1) * baseSum step (fun _ => 1) count := by
    omega
  rw [hsub, Nat.mul_div_cancel_left _ hpos]

private lemma swarMask_eq_baseSum {w : ℕ} (hw : 0 < w) (m : ℕ) :
    swarMask w m = baseSum (2 * w) (fun _ => 2 ^ w - 1) m := by
  unfold swarMask
  rw [Nat.one_shiftLeft, geomMask_eq_baseSum (by omega : 0 < 2 * w)]
  unfold baseSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mod_two_mul_eq (w i : ℕ) :
    i % (2 * w) = w * ((i / w) % 2) + i % w := by
  have h1 := Nat.div_add_mod i (2 * w)
  have h2 := Nat.div_add_mod i w
  have h3 := Nat.div_add_mod (i / w) 2
  have hdiv : i / (2 * w) = (i / w) / 2 := by
    rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
  have hmul : w * (i / w) = 2 * w * (i / (2 * w)) + w * ((i / w) % 2) := by
    rw [hdiv]
    calc
      w * (i / w) = w * (2 * (i / w / 2) + i / w % 2) := by rw [h3]
      _ = 2 * w * (i / w / 2) + w * (i / w % 2) := by ring
  omega

private lemma swarMask_testBit {w : ℕ} (hw : 0 < w) (m i : ℕ) :
    (swarMask w m).testBit i = decide (i / w < 2 * m ∧ (i / w) % 2 = 0) := by
  rw [swarMask_eq_baseSum hw, testBit_baseSum (by omega : 0 < 2 * w)
    (fun _ _ => by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 2 ^ w := Nat.two_pow_pos w
      omega)]
  have hdiv : i / (2 * w) = (i / w) / 2 := by
    rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
  have hmod := mod_two_mul_eq w i
  have hrem_lt : i % w < w := Nat.mod_lt i hw
  by_cases hlt : i / (2 * w) < m
  · rw [if_pos hlt, testBit_two_pow_sub_one]
    have hlt2 : i / w < 2 * m := by omega
    by_cases hev : (i / w) % 2 = 0
    · rw [hev, mul_zero, zero_add] at hmod
      simp [hlt2, hev, hmod, hrem_lt]
    · have hodd : (i / w) % 2 = 1 := by omega
      rw [hodd, mul_one] at hmod
      have hnot : ¬ i % (2 * w) < w := by omega
      simp [hlt2, hev, hnot]
  · rw [if_neg hlt]
    have hnot : ¬ (i / w < 2 * m ∧ (i / w) % 2 = 0) := by omega
    simp [hnot]

private lemma swarStep_eq {w : ℕ} (hw : 0 < w) {m : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < 2 * m, f j < 2 ^ w) :
    swarStep w m (baseSum w f (2 * m)) =
      baseSum (2 * w) (fun k => f (2 * k) + f (2 * k + 1)) m := by
  have hf_even : ∀ k < m, f (2 * k) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hf_odd : ∀ k < m, f (2 * k + 1) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k + 1) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : (baseSum w f (2 * m)) &&& swarMask w m = baseSum (2 * w) (fun k => f (2 * k)) m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_baseSum hw hf, swarMask_testBit hw,
      testBit_baseSum (by omega : 0 < 2 * w) hf_even]
    have hdiv : i / (2 * w) = (i / w) / 2 := by
      rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
    have hmod := mod_two_mul_eq w i
    by_cases hlt : i / (2 * w) < m
    · rw [if_pos hlt]
      have hlt2 : i / w < 2 * m := by omega
      rw [if_pos hlt2]
      by_cases hev : (i / w) % 2 = 0
      · rw [hev, mul_zero, zero_add] at hmod
        have heq : 2 * (i / (2 * w)) = i / w := by omega
        simp [hlt2, hev, heq, hmod]
      · have hodd : (i / w) % 2 = 1 := by omega
        rw [hodd, mul_one] at hmod
        have hmod_ge : w ≤ i % (2 * w) := by omega
        simp [hlt2, hev, testBit_eq_false_of_lt_two_pow (hf (2 * (i / (2 * w))) (by omega)) hmod_ge]
    · rw [if_neg hlt]
      have hnot : ¬ (i / w < 2 * m ∧ (i / w) % 2 = 0) := by omega
      simp [hnot]
  have h2 : ((baseSum w f (2 * m)) >>> w) &&& swarMask w m =
      baseSum (2 * w) (fun k => f (2 * k + 1)) m := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_baseSum hw hf, swarMask_testBit hw,
      testBit_baseSum (by omega : 0 < 2 * w) hf_odd]
    have hshift_div : (w + i) / w = i / w + 1 := by
      rw [Nat.add_div_left i hw, add_comm]
    have hshift_mod : (w + i) % w = i % w := Nat.add_mod_left w i
    have hdiv : i / (2 * w) = (i / w) / 2 := by
      rw [mul_comm 2 w, Nat.div_div_eq_div_mul]
    have hmod := mod_two_mul_eq w i
    by_cases hlt : i / (2 * w) < m
    · rw [if_pos hlt]
      have hlt2 : i / w < 2 * m := by omega
      by_cases hev : (i / w) % 2 = 0
      · rw [hev, mul_zero, zero_add] at hmod
        have hlt3 : (w + i) / w < 2 * m := by omega
        have heq : 2 * (i / (2 * w)) + 1 = (w + i) / w := by omega
        have hrem : i % (2 * w) = (w + i) % w := by omega
        simp [hlt2, hev, hlt3, heq, hrem]
      · have hodd : (i / w) % 2 = 1 := by omega
        rw [hodd, mul_one] at hmod
        have hmod_ge : w ≤ i % (2 * w) := by omega
        simp [hlt2, hev,
          testBit_eq_false_of_lt_two_pow (hf (2 * (i / (2 * w)) + 1) (by omega)) hmod_ge]
    · rw [if_neg hlt]
      have hnot : ¬ (i / w < 2 * m ∧ (i / w) % 2 = 0) := by omega
      simp [hnot]
  unfold swarStep
  rw [h1, h2]
  unfold baseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sum_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) = ∑ j ∈ Finset.range (2 * m), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma baseSum_modEq {w : ℕ} (f : ℕ → ℕ) (N : ℕ) :
    baseSum w f N ≡ ∑ j ∈ Finset.range N, f j [MOD (2 ^ w - 1)] := by
  have hbase : 2 ^ w ≡ 1 [MOD (2 ^ w - 1)] := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [Nat.ModEq]
    have h2 : 2 ^ w = (2 ^ w - 1) + 1 := (Nat.sub_add_cancel h1).symm
    conv_lhs => arg 1; rw [h2]
    rw [Nat.add_mod_left]
  induction N with
  | zero => simp [baseSum, Nat.ModEq]
  | succ N ih =>
    unfold baseSum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ih.add ?_
    have hpow : 2 ^ (w * N) ≡ 1 [MOD (2 ^ w - 1)] := by
      rw [pow_mul]
      simpa using hbase.pow N
    simpa using hpow.mul_left (f N)

private lemma swarPopcount_eq (K : ℕ) (hK : 16 * (2 * K) < 4294967295) (f : ℕ → ℕ)
    (hf : ∀ j < 16 * (2 * K), f j ≤ 1) :
    swarPopcount K (baseSum 1 f (16 * (2 * K))) = ∑ j ∈ Finset.range (16 * (2 * K)), f j := by
  let f1 := fun k => f (2 * k) + f (2 * k + 1)
  let f2 := fun k => f1 (2 * k) + f1 (2 * k + 1)
  let f3 := fun k => f2 (2 * k) + f2 (2 * k + 1)
  let f4 := fun k => f3 (2 * k) + f3 (2 * k + 1)
  have hf0 : ∀ j < 2 * (8 * (2 * K)), f j < 2 ^ 1 := fun j hj => by
    have := hf j (by omega); omega
  have hf1_le : ∀ j < 2 * (4 * (2 * K)), f1 j ≤ 2 := fun j hj => by
    have h1 := hf (2 * j) (by omega)
    have h2 := hf (2 * j + 1) (by omega)
    dsimp [f1]; omega
  have hf1 : ∀ j < 2 * (4 * (2 * K)), f1 j < 2 ^ 2 := fun j hj => by
    have := hf1_le j hj; omega
  have hf2_le : ∀ j < 2 * (2 * (2 * K)), f2 j ≤ 4 := fun j hj => by
    have h1 := hf1_le (2 * j) (by omega)
    have h2 := hf1_le (2 * j + 1) (by omega)
    dsimp [f2]; omega
  have hf2 : ∀ j < 2 * (2 * (2 * K)), f2 j < 2 ^ 4 := fun j hj => by
    have := hf2_le j hj; omega
  have hf3_le : ∀ j < 2 * (2 * K), f3 j ≤ 8 := fun j hj => by
    have h1 := hf2_le (2 * j) (by omega)
    have h2 := hf2_le (2 * j + 1) (by omega)
    dsimp [f3]; omega
  have hf3 : ∀ j < 2 * (2 * K), f3 j < 2 ^ 8 := fun j hj => by
    have := hf3_le j hj; omega
  have hf4 : ∀ j < 2 * K, f4 j < 2 ^ 16 := fun j hj => by
    have h1 := hf3_le (2 * j) (by omega)
    have h2 := hf3_le (2 * j + 1) (by omega)
    dsimp [f4]
    omega
  let f5 := fun k => f4 (2*k) + f4 (2*k+1)
  have hs5 : swarStep 16 K (baseSum 16 f4 (2 * K)) = baseSum 32 f5 K := by
    simpa [f5] using swarStep_eq (w := 16) (by decide) (m := K) hf4
  have hs1 : swarStep 1 (8 * (2 * K)) (baseSum 1 f (16 * (2 * K))) = baseSum 2 f1 (8 * (2 * K)) := by
    rw [show 16 * (2 * K) = 2 * (8 * (2 * K)) by ring]
    simpa [f1] using swarStep_eq (w := 1) (by decide) (m := 8 * (2 * K)) hf0
  have hs2 : swarStep 2 (4 * (2 * K)) (baseSum 2 f1 (8 * (2 * K))) = baseSum 4 f2 (4 * (2 * K)) := by
    rw [show 8 * (2 * K) = 2 * (4 * (2 * K)) by ring]
    simpa [f2] using swarStep_eq (w := 2) (by decide) (m := 4 * (2 * K)) hf1
  have hs3 : swarStep 4 (2 * (2 * K)) (baseSum 4 f2 (4 * (2 * K))) = baseSum 8 f3 (2 * (2 * K)) := by
    rw [show 4 * (2 * K) = 2 * (2 * (2 * K)) by ring]
    simpa [f3] using swarStep_eq (w := 4) (by decide) (m := 2 * (2 * K)) hf2
  have hs4 : swarStep 8 (2 * K) (baseSum 8 f3 (2 * (2 * K))) = baseSum 16 f4 (2 * K) := by
    simpa [f4] using swarStep_eq (w := 8) (by decide) (m := (2 * K)) hf3
  have hsum : ∑ k ∈ Finset.range (2 * K), f4 k = ∑ j ∈ Finset.range (16 * (2 * K)), f j := by
    calc
      ∑ k ∈ Finset.range (2 * K), f4 k = ∑ k ∈ Finset.range (2 * (2 * K)), f3 k :=
        sum_range_two_mul f3 (2 * K)
      _ = ∑ k ∈ Finset.range (4 * (2 * K)), f2 k := by
        rw [show 4 * (2 * K) = 2 * (2 * (2 * K)) by ring]; exact sum_range_two_mul f2 (2 * (2 * K))
      _ = ∑ k ∈ Finset.range (8 * (2 * K)), f1 k := by
        rw [show 8 * (2 * K) = 2 * (4 * (2 * K)) by ring]; exact sum_range_two_mul f1 (4 * (2 * K))
      _ = ∑ j ∈ Finset.range (16 * (2 * K)), f j := by
        rw [show 16 * (2 * K) = 2 * (8 * (2 * K)) by ring]; exact sum_range_two_mul f (8 * (2 * K))
  have hlt : ∑ j ∈ Finset.range (16 * (2 * K)), f j < 4294967295 := by
    have hle : ∑ j ∈ Finset.range (16 * (2 * K)), f j ≤ ∑ _j ∈ Finset.range (16 * (2 * K)), 1 :=
      Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.mp hj)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    omega
  unfold swarPopcount
  dsimp only
  rw [hs1, hs2, hs3, hs4, hs5]
  have hmod := baseSum_modEq (w := 32) f5 K
  rw [show 2 ^ 32 - 1 = 4294967295 by decide] at hmod
  have pair : ∑ k ∈ Finset.range K, f5 k = ∑ k ∈ Finset.range (2 * K), f4 k :=
    sum_range_two_mul f4 K
  rw [hmod, pair, hsum, Nat.mod_eq_of_lt hlt]

-- Sieve [s,s+M). Start at the first multiple with cofactor at least 2.
-- It is harmless to generate one extra multiple outside the interval.
private lemma firstMult_spec {s d c : ℕ} (hs : 2 ≤ s) (hd : 0 < d) :
    firstMult s d ≤ c ↔ 2 ≤ c ∧ s ≤ d * c := by
  unfold firstMult
  rw [max_le_iff]
  have hv : (s-1)/d < c ↔ s-1 < d*c := by
    rw [Nat.div_lt_iff_lt_mul hd, mul_comm c d]
  omega

private lemma oneDivisor {s M t d : ℕ} (hs : 2 ≤ s) (ht : t < M) (hd : 2 ≤ d) :
    (geomMask d (M / d + 1) <<< (d * firstMult s d - s)).testBit t = true ↔
      ∃ c, 2 ≤ c ∧ s + t = d * c := by
  have pos : 0 < d := by omega
  have ha := (firstMult_spec hs pos (c := firstMult s d)).mp le_rfl
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    geomMask_eq_baseSum pos, testBit_baseSum pos (fun _ _ => by
      have : 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
      omega)]
  constructor
  · rintro ⟨hle,h⟩
    split_ifs at h with hlt
    have hm := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    refine ⟨firstMult s d + (t - (d * firstMult s d - s)) / d, ha.1.trans (Nat.le_add_right _ _), ?_⟩
    rw [mul_add]
    have hdm := Nat.div_add_mod (t - (d * firstMult s d - s)) d
    omega
  · rintro ⟨c,hc,he⟩
    have ha' := (firstMult_spec hs pos (c := c)).mpr ⟨hc, by omega⟩
    have diff : d * (c - firstMult s d) = d * c - d * firstMult s d :=
      Nat.mul_sub_left_distrib _ _ _
    have hmul := Nat.mul_le_mul_left d ha'
    have hq : c - firstMult s d < M / d + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le pos, mul_comm, diff]
      omega
    refine ⟨by omega, ?_⟩
    rw [show t - (d * firstMult s d - s) = d * (c - firstMult s d) by omega,
      Nat.mul_div_cancel_left _ pos, Nat.mul_mod_right, if_pos hq]
    rfl

private lemma sieveSpec {s M t : ℕ} (hs : 2 ≤ s) (ht : t < M) (B : ℕ) :
    (sieveMask s M B).testBit t = true ↔
    ∃ j < B, (j + 2 ≤ 59 ∨ (j+2).gcd (Nat.factorial 59) = 1) ∧
      ∃ c, 2 ≤ c ∧ s + t = (j+2) * c := by
  induction B with
  | zero => simp [sieveMask]
  | succ B ih =>
    change (if B + 2 ≤ 59 ∨ (B+2).gcd (Nat.factorial 59) = 1 then
      sieveMask s M B ||| (geomMask (B+2) (M / (B+2) + 1) <<<
        ((B+2) * firstMult s (B+2) - s)) else sieveMask s M B).testBit t = true ↔ _
    have split (P : ℕ → Prop) :
        (∃ j < B+1, P j) ↔ (∃ j < B, P j) ∨ P B := by
      constructor
      · rintro ⟨j,hj,h⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h'|rfl
        · exact Or.inl ⟨j,h',h⟩
        · exact Or.inr h
      · rintro (⟨j,hj,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨B,by omega,h⟩
    rw [split]
    split_ifs with hg
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, oneDivisor hs ht (by omega), and_iff_right hg]
    · rw [ih]
      simp only [hg, false_and, or_false]

private lemma unmarked {s M B t : ℕ} (hs : 2 ≤ s) (ht : t < M)
    (htB : s + t < (B + 2) ^ 2) :
    (sieveMask s M B).testBit t = false ↔ (s+t).Prime := by
  constructor
  · intro hf
    by_contra hnp
    let p := (s+t).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hsq : p ^ 2 ≤ s+t := Nat.minFac_sq_le_self (by omega) hnp
    have h2 := hp.two_le
    have hlt : p < B+2 := by nlinarith
    obtain ⟨c,hc⟩ := (Nat.minFac_dvd (s+t) : p ∣ s+t)
    have hc2 : 2 ≤ c := by
      by_contra hlt'
      rcases (by omega : c = 0 ∨ c = 1) with rfl|rfl
      · omega
      · rw [mul_one] at hc
        exact hnp (by rw [hc]; exact hp)
    have hg : p ≤ 59 ∨ p.gcd (Nat.factorial 59) = 1 :=
      (le_or_gt p 59).imp_right fun h => (hp.coprime_factorial_of_lt h).gcd_eq_one
    have hh : (sieveMask s M B).testBit t = true := by
      apply (sieveSpec hs ht B).mpr
      refine ⟨p-2, by omega, ?_⟩
      rw [Nat.sub_add_cancel h2]
      exact ⟨hg,c,hc2,hc⟩
    simp [hf] at hh
  · intro hp
    cases hb : (sieveMask s M B).testBit t with
    | false => rfl
    | true =>
      obtain ⟨j,_,_,c,hc,he⟩ := (sieveSpec hs ht B).mp hb
      rcases hp.eq_one_or_self_of_dvd (j+2) ⟨c,he⟩ with h | h
      · omega
      · nlinarith

private lemma segment {s M B K c : ℕ} (hs : 2 ≤ s)
    (hb : s + M ≤ (B + 2)^2) (hl : M = 16 * (2*K)) (hM : M < 4294967295)
    (hval : swarPopcount K (primeMask s M B) = c) :
    Nat.count Nat.Prime (s+M) = Nat.count Nat.Prime s + c := by
  let f := fun i => if (s+i).Prime then 1 else 0
  have mask : primeMask s M B = baseSum 1 f M := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_baseSum (w := 1) (by decide) (fun _ _ => by unfold f; split <;> decide)]
    unfold primeMask
    simp only [Nat.div_one, Nat.mod_one, Nat.testBit_xor, Nat.testBit_and,
      Nat.one_shiftLeft, testBit_two_pow_sub_one]
    by_cases hi : i < M
    · have h := unmarked (B := B) hs hi (by omega)
      cases e : (sieveMask s M B).testBit i with
      | false => simp [hi,f,h.mp e]
      | true =>
        have hn : ¬ (s+i).Prime := fun hp => by rw [h.mpr hp] at e; contradiction
        simp [hi,f,hn]
    · simp [hi]
  have hp : swarPopcount K (baseSum 1 f M) = ∑ j ∈ Finset.range M, f j := by
    rw [hl]
    exact swarPopcount_eq K (by omega) f (fun _ _ => by unfold f; split <;> decide)
  rw [← mask, hval] at hp
  rw [Nat.count_add, Nat.count_eq_card_filter_range (fun k => Nat.Prime (s+k)), Finset.card_filter]
  exact congrArg (Nat.count Nat.Prime s + ·) hp.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveValue0 : swarPopcount 62500 (primeMask 2 2000000 1415) = 148933 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveValue1 : swarPopcount 62500 (primeMask 2000002 2000000 2001) = 134213 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveValue2 : swarPopcount 62500 (primeMask 4000002 2000000 2450) = 129703 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveValue3 : swarPopcount 62500 (primeMask 6000002 2000000 2829) = 126928 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveValue4 : swarPopcount 62500 (primeMask 8000002 2000000 3163) = 124802 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem sieveValue5 : swarPopcount 62500 (primeMask 10000002 2000000 3465) = 123481 := by
  decide +kernel

private lemma counted : π 12000001 = 788060 := by
  have z : Nat.count Nat.Prime 2 = 0 := by decide
  have v0 := segment (by decide) (by decide) (by decide) (by decide) sieveValue0
  have v1 := segment (by decide) (by decide) (by decide) (by decide) sieveValue1
  have v2 := segment (by decide) (by decide) (by decide) (by decide) sieveValue2
  have v3 := segment (by decide) (by decide) (by decide) (by decide) sieveValue3
  have v4 := segment (by decide) (by decide) (by decide) (by decide) sieveValue4
  have v5 := segment (by decide) (by decide) (by decide) (by decide) sieveValue5
  norm_num only [Nat.reduceAdd] at v0 v1 v2 v3 v4 v5
  change Nat.count Nat.Prime 12000002 = 788060
  rw [v5,v4,v3,v2,v1,v0,z]

private lemma pi_window (n : ℕ) (hl : 12000000 ≤ n) (hu : n ≤ 12001000) :
    788059 ≤ π n ∧ π n ≤ 788561 := by
  have h₁ := Nat.primeCounting_add_le (a := 2) (k := 12000000) (by decide) (by decide) 1
  have h₂ := Nat.primeCounting_add_le (a := 2) (k := 12000000) (by decide) (by decide) 1000
  rw [show Nat.totient 2 = 1 by decide] at h₁ h₂
  have h₃ := Nat.monotone_primeCounting hl
  have h₄ := Nat.monotone_primeCounting hu
  have h₅ := Nat.monotone_primeCounting (show 12000000 ≤ 12000001 by decide)
  norm_num only [Nat.reduceAdd] at h₁ h₂
  have h := counted
  omega

open Real MeasureTheory
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387008
-- Adapted from @MonMothma1ABY's reduction OeisA38098.conjecture1.R1.H4.R1.H1.R1,
-- lines 25–94 and 153–168. Work with variable upper endpoint and a degree-45
-- truncation. The same uniform remainder also certifies the two log bounds.

set_option maxHeartbeats 4000000 in
private lemma exp_lo :
    (∑ k ∈ range 46, (16.3004 : ℝ)^k / (k.factorial : ℝ)) ≤ 11999999 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 4000000 in
private lemma exp_hi :
    (12001001 : ℝ) ≤ (∑ k ∈ range 46, (16.30051 : ℝ)^k / (k.factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 4000000 in
private lemma poly_lo :
    (788260 : ℝ) ≤ ∑ k ∈ range 45, (16.3004 : ℝ)^(k+1) /
      ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 4000000 in
private lemma poly_hi :
    (∑ k ∈ range 45, (16.30051 : ℝ)^(k+1) /
      ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)) ≤ 788350 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 4000000 in
private lemma poly_init :
    (∑ k ∈ range 45, (0.7 : ℝ)^(k+1) /
      ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)) ≤ 1 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma series_error {x : ℝ} (lo : 0.5 ≤ x) (hi : x ≤ 17) :
    |exp x - ∑ k ∈ range 46, x^k / (k.factorial : ℝ)| ≤ 0.15 := by
  have h0 : 0 ≤ x := by linarith
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 46)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; norm_num; linarith)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h
  have hreal : |exp x - ∑ k ∈ range 46, x^k / (k.factorial : ℝ)| ≤
      x^46 / (Nat.factorial 46 : ℝ) * 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact h
  refine hreal.trans (le_trans (b := (17:ℝ)^46 / (Nat.factorial 46 : ℝ) * 2) ?_ ?_)
  · gcongr
  · norm_num [Nat.factorial]

private lemma series_deriv {x : ℝ} (hx : 0 < x) (N : ℕ) :
    HasDerivAt (fun u : ℝ => log u + ∑ k ∈ range N,
      u^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ))
      ((∑ k ∈ range (N+1), x^k / (k.factorial : ℝ)) / x) x := by
  rw [sum_range_succ', add_div, Finset.sum_div, add_comm]
  refine HasDerivAt.add ?_ (HasDerivAt.fun_sum (fun k _ => ?_))
  · simpa using Real.hasDerivAt_log hx.ne'
  · have h := (((hasDerivAt_id' x).pow (k+1)).div_const
      ((k+1 : ℕ).factorial : ℝ)).div_const ((k+1 : ℕ) : ℝ)
    convert h using 1 <;> first | rfl | skip
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp

private lemma li_derivative {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun u => ∫ v in (2:ℝ)..u, 1 / log v) (1 / log x) x := by
  have int : IntervalIntegrable (fun v : ℝ => 1 / log v) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : 2 ≤ x)]
    intro t ht
    have ht' : 1 < t := by linarith [ht.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos ht').ne').continuousWithinAt
  have h : 0 < log x := Real.log_pos (by linarith)
  have cont : ContinuousAt (fun v : ℝ => 1 / log v) x :=
    continuousAt_const.div (Real.continuousAt_log (by linarith)) (by linarith)
  have meas : StronglyMeasurableAtFilter (fun v : ℝ => 1 / log v) (𝓝 x)
      MeasureTheory.volume := by
    exact (show Measurable (fun v : ℝ => 1 / log v) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  exact intervalIntegral.integral_hasDerivAt_right int meas cont

private lemma approx {y : ℝ} (hy : 2 < y) (h : log y ≤ 17) (L : ℝ → ℝ) (hL : ∀ y : ℝ, 2 ≤ y → HasDerivAt L (1 / log y) y)
    (P : ℝ → ℝ) (hP : ∀ x, 0 < x → HasDerivAt P
      ((∑ k ∈ range 46, x^k / (k.factorial : ℝ)) / x) x) :
    |(L y - P (log y)) - (L 2 - P (log 2))| ≤ 6 := by
  have hab : log 2 < log y := Real.log_lt_log (by norm_num) hy
  let R (x : ℝ) := L (exp x) - P x
  let g (x : ℝ) := (exp x - ∑ k ∈ range 46, x^k / (k.factorial : ℝ)) / x
  have drv (x : ℝ) (h : log 2 ≤ x) : HasDerivAt R (g x) x := by
    have ex : 2 ≤ exp x := by simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr h
    have hx : 0 < x := by linarith [log_two_gt_d9]
    have d := (hL _ ex).comp x (Real.hasDerivAt_exp x)
    have z := d.sub (hP x hx)
    convert z using 1 <;> first | rfl | skip
    simp only [g, Real.log_exp]
    ring
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope R g hab
    (fun x hx => (drv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => drv x hx.1.le)
  have hc1 : 0.5 ≤ c := by linarith [hc.1, log_two_gt_d9]
  have hc2 : c ≤ 17 := hc.2.le.trans h
  have hgc : |g c| ≤ 0.3 := by
    unfold g
    rw [abs_div, abs_of_pos (by linarith : 0 < c), div_le_iff₀ (by linarith)]
    linarith [series_error hc1 hc2]
  rw [e, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)] at hgc
  dsimp only [R] at hgc
  rw [Real.exp_log (by linarith : 0 < y), Real.exp_log (by norm_num : (0:ℝ)<2)] at hgc
  linarith [log_two_gt_d9]

private lemma log_window {y : ℝ} (lo : 12000000 ≤ y) (hi : y ≤ 12001000) :
    16.3004 ≤ log y ∧ log y ≤ 16.30051 := by
  have hy : 0 < y := by linarith
  constructor
  · rw [Real.le_log_iff_exp_le hy]
    have e := abs_le.mp (series_error (x := 16.3004) (by norm_num) (by norm_num))
    linarith only [e.2, exp_lo, lo]
  · rw [Real.log_le_iff_le_exp hy]
    have e := abs_le.mp (series_error (x := 16.30051) (by norm_num) (by norm_num))
    linarith only [e.1, exp_hi, hi]

private lemma li_window {y : ℝ} (lo : 12000000 ≤ y) (hi : y ≤ 12001000) :
    (∫ t in (2:ℝ)..y, 1 / log t) ∈ Set.Icc (788200:ℝ) 788400 := by
  let S (x : ℝ) := ∑ k ∈ range 45, x^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)
  have mono {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) : S x ≤ S z := by
    unfold S
    exact Finset.sum_le_sum (fun i _ => by gcongr)
  obtain ⟨ll,lu⟩ := log_window lo hi
  have h2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have s0 : 0 ≤ S (log 2) := by
    unfold S
    positivity
  have s1 : S (log 2) ≤ 1 :=
    (mono h2.le (show log 2 ≤ 0.7 by linarith [log_two_lt_d9])).trans poly_init
  have s2 : 788260 ≤ S (log y) := poly_lo.trans (mono (by norm_num) ll)
  have s3 : S (log y) ≤ 788350 := (mono (by linarith) lu).trans poly_hi
  have e := approx (y := y) (by linarith) (by linarith)
    (fun x => ∫ t in (2:ℝ)..x, 1 / log t) (fun _ h => li_derivative h)
    (fun x => log x + S x) (fun x hx => series_deriv hx 45)
  rw [abs_le, intervalIntegral.integral_same] at e
  have loglo := Real.log_le_log h2 (show log 2 ≤ log y by linarith [log_two_lt_d9])
  have loghi := Real.log_le_sub_one_of_pos (show 0 < log y by linarith)
  have l2lo : -1 ≤ log (log 2) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos h2)
    have : 1 / log 2 ≤ 2 := (div_le_iff₀ h2).mpr (by linarith [log_two_gt_d9])
    rw [one_div] at this
    linarith
  exact ⟨by linarith only [e.1,s1,s2,loglo], by linarith only [e.2,s0,s3,loghi,l2lo,lu]⟩

theorem prime_error (n : ℕ) (hl : 12000000 ≤ n) (hu : n ≤ 12001000) :
    |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / log t| ≤
      (n:ℝ) / (100 * log (2 * (n:ℝ)) ^ 2) := by
  have lo : (12000000 : ℝ) ≤ n := by exact_mod_cast hl
  have hi : (n:ℝ) ≤ 12001000 := by exact_mod_cast hu
  have lp : 0 < log (2 * (n:ℝ)) := Real.log_pos (by linarith)
  have lu : log (2 * (n:ℝ)) ≤ 18 := by
    rw [log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
    linarith [log_two_lt_d9, (log_window lo hi).2]
  have hp := pi_window n hl hu
  have pc : 788059 ≤ (π n : ℝ) ∧ (π n : ℝ) ≤ 788561 := by exact_mod_cast hp
  have li := li_window lo hi
  refine le_trans (b := 370) (abs_le.mpr ⟨?_,?_⟩) ?_
  · linarith only [li.2,pc.1]
  · linarith only [li.1,pc.2]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_le_sq₀ lp.le (show (0:ℝ) ≤ 18 by norm_num) |>.mpr lu]

end OMA.PrimeCountWindow

theorem OMA.solution : OMA.R_oeis_a342839_R2_H1_R1.H1 :=
  OMA.PrimeCountWindow.prime_error
