import OMAReductions.R_oeis_a290735_R1_H2_R1

-- Step oeis-a290735.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a290735.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ k : ℕ, 7 ≤ k → k ≤ 307 → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 1) + 1),       PowerSeries.coeff (3 * k + 1) (OMA.S_oeis_a290735.term m)

-- Credit: @tarnhold for the integer coefficient lemmas from R1, reproduced below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290735.R1.lean
-- Source: https://oeis.org/A290735
-- Source: https://georgeandrews1.github.io/pdf/320.pdf (Andrews, Lemma 3.2)

namespace CoeffTable

private lemma finset_sum_range_eq_list (k : ℕ) (g : ℕ → ℤ) :
    ∑ x ∈ Finset.range k, g x = ((List.range k).map g).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private noncomputable def toPS (f : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (f n : ℚ)

private def divOneSubPow (s : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n / s + 1)).map fun q => f (n - q * s)).sum

private lemma divOneSubPow_eq_finset_sum (s : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    divOneSubPow s f n = ∑ q ∈ Finset.range (n / s + 1), f (n - q * s) :=
  (finset_sum_range_eq_list (n / s + 1) fun q => f (n - q * s)).symm

private lemma divOneSubPow_lt {s : ℕ} (f : ℕ → ℤ) {n : ℕ} (hns : n < s) :
    divOneSubPow s f n = f n := by
  rw [divOneSubPow_eq_finset_sum, Nat.div_eq_of_lt hns]
  simp

private lemma divOneSubPow_ge {s : ℕ} (hs : 0 < s) (f : ℕ → ℤ) {n : ℕ} (hsn : s ≤ n) :
    divOneSubPow s f n = f n + divOneSubPow s f (n - s) := by
  rw [divOneSubPow_eq_finset_sum, divOneSubPow_eq_finset_sum]
  have hdiv : n / s = (n - s) / s + 1 := Nat.div_eq_sub_div hs hsn
  rw [hdiv, Finset.sum_range_succ']
  simp only [zero_mul, Nat.sub_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have heq : n - (q + 1) * s = n - s - q * s := by
    have : (q + 1) * s = s + q * s := by ring
    omega
  rw [heq]

private lemma one_sub_X_pow_mul_toPS {s : ℕ} (hs : 0 < s) (f : ℕ → ℤ) :
    (1 - PowerSeries.X ^ s) * toPS (divOneSubPow s f) = toPS f := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  unfold toPS
  simp only [PowerSeries.coeff_mk]
  split_ifs with hsn
  · rw [divOneSubPow_ge hs f hsn]
    push_cast
    ring
  · rw [divOneSubPow_lt f (by omega)]
    ring

private def deltaZero (n : ℕ) : ℤ :=
  if n = 0 then 1 else 0

private lemma toPS_deltaZero : toPS deltaZero = 1 := by
  ext n
  unfold toPS deltaZero
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs <;> simp

private def prodInvCoeff : ℕ → ℕ → ℤ
  | 0 => divOneSubPow 1 deltaZero
  | m + 1 => divOneSubPow (2 * (m + 1) + 1) (prodInvCoeff m)

private def invDenCoeff (m : ℕ) : ℕ → ℤ :=
  divOneSubPow (2 * m + 1) (prodInvCoeff m)

private lemma prod_mul_toPS_prodInvCoeff (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1))) *
      toPS (prodInvCoeff m) = 1 := by
  induction m with
  | zero =>
    rw [Finset.prod_range_one]
    simp only [mul_zero, zero_add, pow_one, prodInvCoeff]
    have h := one_sub_X_pow_mul_toPS (s := 1) (by omega) deltaZero
    simpa [pow_one, toPS_deltaZero] using h
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    change (∏ j ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1))) *
      ((1 - PowerSeries.X ^ (2 * (m + 1) + 1)) *
        toPS (divOneSubPow (2 * (m + 1) + 1) (prodInvCoeff m))) = 1
    rw [one_sub_X_pow_mul_toPS (by omega), ih]

private lemma den_mul_toPS_invDenCoeff (m : ℕ) :
    OMA.S_oeis_a290735.den m * toPS (invDenCoeff m) = 1 := by
  unfold OMA.S_oeis_a290735.den invDenCoeff
  rw [mul_assoc, one_sub_X_pow_mul_toPS (by omega), prod_mul_toPS_prodInvCoeff]

private lemma constantCoeff_den_eq_one (m : ℕ) :
    PowerSeries.constantCoeff (OMA.S_oeis_a290735.den m) = 1 := by
  unfold OMA.S_oeis_a290735.den
  rw [map_mul, map_prod]
  have h1 : ∀ k : ℕ, PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - PowerSeries.X ^ (2 * k + 1)) = 1 := by
    intro k
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  rw [h1 m, mul_one]
  refine Finset.prod_eq_one fun j _ => h1 j

private lemma inv_den_eq_of_mul_eq_one {m : ℕ} {g : PowerSeries ℚ}
    (hg : OMA.S_oeis_a290735.den m * g = 1) :
    (OMA.S_oeis_a290735.den m)⁻¹ = g := by
  have hne : PowerSeries.constantCoeff (OMA.S_oeis_a290735.den m) ≠ 0 := by
    rw [constantCoeff_den_eq_one]
    norm_num
  calc
    (OMA.S_oeis_a290735.den m)⁻¹ = (OMA.S_oeis_a290735.den m)⁻¹ * (OMA.S_oeis_a290735.den m * g) := by
      rw [hg, mul_one]
    _ = ((OMA.S_oeis_a290735.den m)⁻¹ * OMA.S_oeis_a290735.den m) * g := by ring
    _ = (OMA.S_oeis_a290735.den m * (OMA.S_oeis_a290735.den m)⁻¹) * g := by
      rw [mul_comm (OMA.S_oeis_a290735.den m)⁻¹]
    _ = 1 * g := by rw [PowerSeries.mul_inv_cancel _ hne]
    _ = g := one_mul g

private lemma inv_den_eq_toPS_invDenCoeff (m : ℕ) :
    (OMA.S_oeis_a290735.den m)⁻¹ = toPS (invDenCoeff m) :=
  inv_den_eq_of_mul_eq_one (den_mul_toPS_invDenCoeff m)

private def termCoeffInt (m n : ℕ) : ℤ :=
  if m * (m + 1) ≤ n then (-1) ^ m * invDenCoeff m (n - m * (m + 1)) else 0

private lemma coeff_term_eq_termCoeffInt (m n : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a290735.term m) = (termCoeffInt m n : ℚ) := by
  unfold OMA.S_oeis_a290735.term termCoeffInt
  rw [inv_den_eq_toPS_invDenCoeff, mul_assoc]
  have hsign : ((-1 : PowerSeries ℚ) ^ m) = PowerSeries.C ((-1 : ℚ) ^ m) := by
    simp
  rw [hsign, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  unfold toPS
  simp only [PowerSeries.coeff_mk]
  split_ifs
  · push_cast
    ring
  · simp

private lemma coeff_term_eq_zero_of_lt {m n : ℕ} (hmn : n < m * (m + 1)) :
    PowerSeries.coeff n (OMA.S_oeis_a290735.term m) = 0 := by
  rw [coeff_term_eq_termCoeffInt]
  unfold termCoeffInt
  rw [if_neg (by omega), Int.cast_zero]

/- For each geometric series division the coefficients satisfy
   y[n] = x[n] + y[n-s], with negative indices read as zero.
   Generate candidate rows in base 2^96, retaining indices 0 through 922.
   We check that recurrence separately at EVERY digit. Thus correctness
   does not assume the packed products are carry-free. -/

private def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i) n

private def digit (z i : Nat) : Nat := (z >>> (96 * i)) % (1 <<< 96)

private def extend (s z : Nat) : Nat :=
  let d := 96 * s
  let u := ((1 <<< (d * (922 / s + 1))) - 1) / ((1 <<< d) - 1)
  (z * u) % (1 <<< (96 * 923))

private def row (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun j z => extend (2 * j + 1) z) i

private def doubled (m : Nat) : Nat := extend (2 * m + 1) (row (m+1))

private def checkStep (s x y n : Nat) : Bool :=
  digit y n == digit x n + (if s ≤ n then digit y (n - s) else 0)

private def checkRow (m : Nat) : Bool :=
  allBelow 923 fun n =>
    checkStep (2*m+1) (row m) (row (m+1)) n &&
    checkStep (2*m+1) (row (m+1)) (doubled m) n

private def contribution (m n : Nat) : Int :=
  if m * (m+1) ≤ n then (-1)^m * (digit (doubled m) (n - m*(m+1)) : Int) else 0

private def partialSum (n t : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun i b => b + contribution i n) t

private def testIndex (j : Nat) : Bool := decide (1 ≤ partialSum (3*(j+7)+1) 31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem base_check : allBelow 923 (fun n => digit (row 0) n == (if n = 0 then 1 else 0)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rows_check : allBelow 31 checkRow = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem sums_check : allBelow 301 testIndex = true := by decide +kernel

private lemma of_check {p : ℕ → Bool} {n : ℕ} (h : allBelow n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (allBelow n p && p n) = true at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact b
    · exact ih a i hlt

private def Matches (x : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ n < 923, (digit x n : ℤ) = f n

private lemma div_ok {s x y : ℕ} {f : ℕ → ℤ} (hs : 0 < s) (hx : Matches x f)
    (h : ∀ n < 923, checkStep s x y n = true) :
    Matches y (divOneSubPow s f) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : digit y n = digit x n + (if s ≤ n then digit y (n-s) else 0) := by
      simpa only [checkStep, beq_iff_eq] using h n hn
    rw [e, Nat.cast_add, hx n hn]
    by_cases le : s ≤ n
    · rw [if_pos le, ih (n-s) (by omega) (by omega), divOneSubPow_ge hs f le]
    · rw [if_neg le, Nat.cast_zero, add_zero, divOneSubPow_lt f (by omega : n < s)]

private lemma init_ok : Matches (row 0) deltaZero := by
  intro n hn
  have h := of_check base_check n hn
  simp only [beq_iff_eq] at h
  rw [h]
  unfold deltaZero
  split <;> simp

private lemma prod_ok (m : ℕ) (hm : m < 31) : Matches (row (m+1)) (prodInvCoeff m) := by
  induction m with
  | zero =>
    rw [prodInvCoeff]
    apply div_ok (by decide : 0 < 1) init_ok
    intro n hn
    exact (Bool.and_eq_true_iff.mp (of_check (of_check rows_check 0 (by decide)) n hn)).1
  | succ m ih =>
    rw [prodInvCoeff]
    apply div_ok (by omega) (ih (by omega))
    intro n hn
    exact (Bool.and_eq_true_iff.mp (of_check (of_check rows_check (m+1) hm) n hn)).1

private lemma den_ok (m : ℕ) (hm : m < 31) : Matches (doubled m) (invDenCoeff m) := by
  unfold invDenCoeff
  apply div_ok (by omega) (prod_ok m hm)
  intro n hn
  exact (Bool.and_eq_true_iff.mp (of_check (of_check rows_check m hm) n hn)).2

private lemma contribution_ok (m n : ℕ) (hm : m < 31) (hn : n < 923) :
    contribution m n = termCoeffInt m n := by
  unfold contribution termCoeffInt
  split
  · rw [den_ok m hm _ (by omega)]
  · rfl

private lemma partialSum_ok (n t : ℕ) :
    partialSum n t = ∑ m ∈ Finset.range t, contribution m n := by
  induction t with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma total_ok (n : ℕ) (hn : n < 923) :
    (partialSum n 31 : ℚ) =
      ∑ m ∈ Finset.range (Nat.sqrt n + 1), PowerSeries.coeff n (OMA.S_oeis_a290735.term m) := by
  rw [partialSum_ok, Int.cast_sum]
  have hsqrt : Nat.sqrt n + 1 ≤ 31 := Nat.succ_le_of_lt (Nat.sqrt_lt.mpr (lt_trans hn (by decide : 923 < 31 * 31)))
  calc
    _ = ∑ m ∈ Finset.range 31, PowerSeries.coeff n (OMA.S_oeis_a290735.term m) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [coeff_term_eq_termCoeffInt, contribution_ok m n (Finset.mem_range.mp hm) hn]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono hsqrt)
      intro m _ hnot
      rw [Finset.mem_range] at hnot
      apply coeff_term_eq_zero_of_lt
      have hlt := Nat.lt_succ_sqrt' n
      have hle : Nat.sqrt n + 1 ≤ m := by omega
      rw [pow_two] at hlt
      exact hlt.trans_le (Nat.mul_le_mul hle (by omega))

end CoeffTable

open CoeffTable

theorem OMA.solution : OMA.R_oeis_a290735_R1_H2_R1.H1 := by
  intro k hlo hhi
  have hc := of_check sums_check (k - 7) (by omega)
  unfold testIndex at hc
  rw [Nat.sub_add_cancel hlo] at hc
  rw [← total_ok _ (by omega)]
  exact_mod_cast of_decide_eq_true hc
