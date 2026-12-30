import OMAStatements.S_oeis_a266841
open OMA.S_oeis_a266841 PowerSeries Finset

-- The left part of each row alternates. Its contribution is a geometric sum
-- with ratio 100. The right part is either a string of ones or all zeros.
lemma localRule (l c r : Bool) :
    (69 : ℕ).testBit (4*l.toNat+2*c.toNat+r.toNat) ↔ ¬ r ∧ (¬ l ∨ c) := by
  cases l <;> cases c <;> cases r <;> decide

lemma pat (n : ℕ) : ∀ i : ℤ, state 69 n i ↔
    (i < -(n:ℤ) ∧ n%2 = 1) ∨ (-(n:ℤ) ≤ i ∧ i ≤ 0 ∧ i%2 = 0) ∨ (1 < i ∧ n%2 = 1) := by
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

lemma digit (n i : ℕ)  (h : i < 2*n+1) :
    (state 69 n ((n:ℤ)-i)).toNat * 10^i = if (i+1<n ∧ n%2=1) ∨ (n ≤ i ∧ (i-n)%2=0) then 10^i else 0 := by
  split
  · rw [(pat n _).2 (by omega)]
    simp
  · have u : ¬state 69 n ((n:ℤ)-i) := by rw [pat]; omega
    simp [Bool.eq_false_iff.mpr u]

lemma rows (n : ℕ) : a n = (if n%2=1 then ∑ i ∈ range (n-1), 10^i else 0) + 10^n * alt (n+1) := by
  rw [a, rowDigits, show 2*n+1 = n+(n+1) by omega, sum_range_add]
  congr 1
  · rcases n with _|n
    · simp
    rw [sum_range_succ, digit _ _ (by omega), if_neg (by omega), add_zero, Nat.add_sub_cancel]
    split
    · refine sum_congr rfl fun i h => ?_
      have := mem_range.mp h
      rw [digit _ _ (by omega), if_pos (by omega)]
    · refine sum_eq_zero fun i h => ?_
      have := mem_range.mp h
      rw [digit _ _ (by omega), if_neg (by omega)]
  · rw [alt, mul_sum]
    refine sum_congr rfl fun i h => ?_
    have := mem_range.mp h
    rw [digit _ _ (by omega), pow_add]
    split_ifs <;> first | omega | ring

lemma form (n : ℕ) : (a n : ℚ) =
    if n % 2 = 1 then (10 * 100 ^ n + 100 ^ (n/2) - 11) / 99
    else (100 * 100 ^ n - 10 ^ n) / 99 := by
  rw [rows, Nat.cast_add, Nat.cast_mul, af]
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [if_neg (by omega), if_neg (by omega), show (m+m+1+1)/2=m+1 by omega,
      show m+m=2*m by omega]
    push_cast
    norm_num [pow_mul, pow_succ]
    rw [show (10000:ℚ) = 100^2 by norm_num, ← pow_mul]
    ring
  · rw [if_pos (by omega), if_pos (by omega), geom,
      show (2*m+1+1+1)/2=m+1 by omega, show (2*m+1)/2=m by omega, Nat.add_sub_cancel]
    push_cast
    norm_num [pow_succ, pow_mul]
    rw [show (10000:ℚ) = 100^2 by norm_num, ← pow_mul]
    ring

lemma recu (n : ℕ) (h : 5 < n) : (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  have t : (a (k+6) : ℚ) = 10101 * a (k+4) - 1010100 * a (k+2) + 1000000 * a k := by
    simp only [form,
      show (k+2)%2=k%2 by omega,
      show (k+2)/2=k/2+1 by omega,
      show (k+4)%2=k%2 by omega,
      show (k+4)/2=k/2+2 by omega,
      show (k+6)%2=k%2 by omega,
      show (k+6)/2=k/2+3 by omega]
    split <;> simp only [pow_add] <;> ring
  simpa using (by exact_mod_cast t : (a (k+6) : ℤ) = 10101 * a (k+4) - 1010100 * a (k+2) + 1000000 * a k)

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266841.main := by
  refine ⟨recu, ?_, fun i h => (form i).trans (if_pos (by obtain ⟨k,h⟩ := h; omega)), fun i h => (form i).trans (if_neg (by obtain ⟨k,h⟩ := h; omega))⟩
  unfold A
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
    show ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X) : ℚ⟦X⟧) = 1-10101*X^2+1010100*X^4-1000000*X^6 by ring]
  ext n
  simp only [← map_ofNat C, mul_add, mul_sub, mul_one, ← mul_assoc, map_sub, map_add,
    coeff_mul_X_pow', coeff_C_mul, coeff_mul_C, coeff_mk, coeff_X_pow, coeff_one, coeff_C, coeff_X]
  by_cases h : n < 6
  · have init : ∀ j < 6, a j = [1,10,10100,101011,101010000,1010101111].getD j 0 := fun j h => by interval_cases j <;> decide +kernel
    interval_cases n <;> norm_num [init]
  · have := congrArg (Int.cast (R:=ℚ)) (recu n (by omega))
    push_cast at this
    simp (disch := omega) only [if_pos,if_neg]
    linarith
