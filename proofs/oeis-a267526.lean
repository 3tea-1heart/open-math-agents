import OMAStatements.S_oeis_a267526
open OMA.S_oeis_a267526 PowerSeries Finset

-- The left part of each row alternates. Its contribution is a geometric sum
-- with ratio 100. The right part is either a string of ones or all zeros.
lemma localRule (l c r : Bool) :
    (141 : ℕ).testBit (4*l.toNat+2*c.toNat+r.toNat) ↔ (¬ l ∧ ¬ r) ∨ (c ∧ r) := by
  cases l <;> cases c <;> cases r <;> decide

lemma pat (n : ℕ) : ∀ i : ℤ, state 141 n i ↔
    (i < -(n:ℤ) ∧ 0 < n) ∨ i = 0 ∨ (2-(n:ℤ) ≤ i ∧ i ≤ 0 ∧ i%2 = 0) ∨ (1 < i ∧ 0 < n) := by
  induction n with
  | zero => intro i; simp [state]; omega
  | succ n ih =>
    intro i
    simp only [state, step, localRule, ih, Nat.cast_succ]
    omega

def alt (k : ℕ) := ∑ i ∈ range k, if i%2 = 0 then 10^i else 0

lemma af (k : ℕ) : (alt k : ℚ) = (100 ^ ((k+1)/2) - 1) / 99 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|_|k
    · norm_num [alt]
    · norm_num [alt]
    have h : alt (k+2) = 1 + 100 * alt k := by
      rw [alt, Nat.add_comm k, sum_range_add, alt, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add]
      split_ifs <;> first | omega | ring
    rw [h, Nat.cast_add, Nat.cast_mul, ih k (by omega),
      show (k+2+1)/2 = (k+1)/2+1 by omega, pow_succ]
    norm_num
    ring

lemma geom (k : ℕ) : ((∑ i ∈ range k, 10^i : ℕ) : ℚ) = (10^k-1)/9 := by
  push_cast
  linarith [geom_sum_mul (10:ℚ) k]

lemma digit (n i : ℕ) (hn : 1 < n) (h : i < 2*n+1) :
    (state 141 n ((n:ℤ)-i)).toNat * 10^i = if i+1<n ∨ (n ≤ i ∧ i+2 ≤ 2*n ∧ (i-n)%2=0) then 10^i else 0 := by
  split
  · rw [(pat n _).2 (by omega)]
    simp
  · have u : ¬state 141 n ((n:ℤ)-i) := by rw [pat]; omega
    simp [Bool.eq_false_iff.mpr u]

lemma rows (n : ℕ) (hn : 1 < n) :
    a n = (∑ i ∈ range (n-1), 10^i) + 10^n * alt (n-1) := by
  rw [a, rowDigits, show 2*n+1=n+(n+1) by omega, sum_range_add]
  congr 1
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [sum_range_succ, digit _ _ hn (by omega), if_neg (by omega), add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun i h => ?_
    have := mem_range.mp h
    rw [digit _ _ hn (by omega), if_pos (by omega)]
  · rw [show n+1=n-1+2 by omega, sum_range_add, alt, mul_sum]
    rw [sum_eq_zero (s:=range 2) (by
      intro i h
      have := mem_range.mp h
      rw [digit _ _ hn (by omega), if_neg (by omega)]), add_zero]
    refine sum_congr rfl fun i h => ?_
    have := mem_range.mp h
    rw [digit _ _ hn (by omega), pow_add]
    split_ifs <;> first | omega | ring

lemma form (n : ℕ) (h : 1 < n) : (a n : ℚ) =
    10 ^ n * (100 ^ (n/2) - 1) / 99 + (10 ^ (n-1) - 1) / 9 := by
  rw [rows n h, Nat.cast_add, Nat.cast_mul, geom, af, Nat.sub_add_cancel (by omega)]
  push_cast
  ring

lemma recu (n : ℕ) (h : 5 < n) : (a n : ℤ) = 11 * a (n - 1) + 9990 * a (n - 2) - 110000 * a (n - 3) + 100000 * a (n - 4) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  have t : (a (k+6) : ℚ) = 11 * a (k+5) + 9990 * a (k+4) - 110000 * a (k+3) + 100000 * a (k+2) := by
    simp (disch := omega) only [form,
      show (k+6)/2=k/2+3 by omega,
      show k+6-1=k+5 by omega,
      show (k+5)/2=(k+1)/2+2 by omega,
      show k+5-1=k+4 by omega,
      show (k+4)/2=k/2+2 by omega,
      show k+4-1=k+3 by omega,
      show (k+3)/2=(k+1)/2+1 by omega,
      show k+3-1=k+2 by omega,
      show (k+2)/2=k/2+1 by omega,
      show k+2-1=k+1 by omega]
    simp only [pow_add] <;> ring
  simpa using (by exact_mod_cast t : (a (k+6) : ℤ) = 11 * a (k+5) + 9990 * a (k+4) - 110000 * a (k+3) + 100000 * a (k+2))

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267526.main := by
  refine ⟨recu, ?_, form⟩
  unfold A
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
    show ((1 - X) * (1 - 10 * X) * (1 - 100 * X) * (1 + 100 * X) : ℚ⟦X⟧) = 1-11*X^1-9990*X^2+110000*X^3-100000*X^4 by ring]
  ext n
  simp only [← map_ofNat C, mul_add, mul_sub, mul_one, ← mul_assoc, map_sub, map_add,
    coeff_mul_X_pow', coeff_C_mul, coeff_mul_C, coeff_mk, coeff_X_pow, coeff_one, coeff_C, coeff_X]
  by_cases h : n < 6
  · have init : ∀ j < 6, a j = [1,10,101,1011,1010111,10101111].getD j 0 := fun j h => by interval_cases j <;> decide +kernel
    interval_cases n <;> norm_num [init]
  · have := congrArg (Int.cast (R:=ℚ)) (recu n (by omega))
    push_cast at this
    simp (disch := omega) only [if_pos,if_neg]
    linarith
