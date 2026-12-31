import OMAStatements.S_oeis_a273312_c2

/-!
Proof for oeis-a273312-c2 (two-dimensional Rule 641). The corrected range is the one the generating function gives.

Idea: from step 2 on every cell of the plane is ON, except the 3 x 3 block at the origin; the centre of that block is ON
at even steps and OFF at odd ones. So the count at step n >= 2 is (2n+1)^2 - 8 or (2n+1)^2 - 9.
-/

open PowerSeries
open OMA.S_oeis_a273312_c2

namespace OMA.P_oeis_a273312_c2

/-- The pattern from step 2 on: all ON, except the 3 x 3 block at the origin, whose centre is ON at even steps. -/
def pat (e : Bool) (x y : ℤ) : Bool :=
  if -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 then (decide (x = 0 ∧ y = 0) && e) else true

lemma pat_far (e : Bool) (x y : ℤ) (h : 2 ≤ x ∨ x ≤ -2 ∨ 2 ≤ y ∨ y ≤ -2) : pat e x y = true := by
  unfold pat
  rw [if_neg (by omega)]

lemma far1 (x y : ℤ) (h : 2 ≤ x ∨ x ≤ -2 ∨ 2 ≤ y ∨ y ≤ -2) : state 641 1 x y = true := by
  have h0 : ¬ (x = 0 ∧ y = 0) := by omega
  have h1 : ¬ (x - 1 = 0 ∧ y = 0) := by omega
  have h2 : ¬ (x + 1 = 0 ∧ y = 0) := by omega
  have h3 : ¬ (x = 0 ∧ y - 1 = 0) := by omega
  have h4 : ¬ (x = 0 ∧ y + 1 = 0) := by omega
  simp only [state, decide_eq_false h0, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
    decide_eq_false h4]
  decide

lemma pat_step (e : Bool) (x y : ℤ) :
    Nat.testBit 641 ((pat e x y).toNat + 2 * ((pat e (x-1) y).toNat + (pat e (x+1) y).toNat +
      (pat e x (y-1)).toNat + (pat e x (y+1)).toNat)) = pat (!e) x y := by
  by_cases h : 3 ≤ x ∨ x ≤ -3 ∨ 3 ≤ y ∨ y ≤ -3
  · rw [pat_far e x y (by omega), pat_far e (x-1) y (by omega), pat_far e (x+1) y (by omega),
      pat_far e x (y-1) (by omega), pat_far e x (y+1) (by omega), pat_far (!e) x y (by omega)]
    decide
  · have hx1 : -2 ≤ x := by omega
    have hx2 : x ≤ 2 := by omega
    have hy1 : -2 ≤ y := by omega
    have hy2 : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> cases e <;> decide

lemma state_eq (t : ℕ) : ∀ x y : ℤ, state 641 (t + 2) x y = pat (decide (t % 2 = 0)) x y := by
  induction t with
  | zero =>
    intro x y
    by_cases h : 3 ≤ x ∨ x ≤ -3 ∨ 3 ≤ y ∨ y ≤ -3
    · rw [pat_far _ x y (by omega), show 0 + 2 = 1 + 1 from rfl, state]
      simp only [far1 x y (by omega), far1 (x-1) y (by omega), far1 (x+1) y (by omega),
        far1 x (y-1) (by omega), far1 x (y+1) (by omega)]
      decide
    · have hx1 : -2 ≤ x := by omega
      have hx2 : x ≤ 2 := by omega
      have hy1 : -2 ≤ y := by omega
      have hy2 : y ≤ 2 := by omega
      interval_cases x <;> interval_cases y <;> decide +kernel
  | succ t ih =>
    intro x y
    have hp : decide ((t + 1) % 2 = 0) = !decide (t % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · have : (t + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (t + 1) % 2 = 0 := by omega
        simp [h, this]
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, state, hp]
    simp only [ih]
    exact pat_step _ x y

/-- A sum over -(K+m)..K+m of a function that vanishes outside -K..K. -/
lemma shrink (f : ℤ → ℤ) (K m : ℕ) (h : ∀ x : ℤ, x < -K ∨ K < x → f x = 0) :
    ∑ i ∈ Finset.range (2 * (K + m) + 1), f ((i : ℤ) - ((K + m : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (2 * K + 1), f ((i : ℤ) - K) := by
  rw [show 2 * (K + m) + 1 = m + (2 * K + 1) + m by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero, Finset.sum_eq_zero (s := Finset.range m)]
  · rw [zero_add, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  · intro i _
    exact h _ (Or.inr (by push_cast; omega))
  · intro i hi
    have := Finset.mem_range.mp hi
    exact h _ (Or.inl (by push_cast; omega))

/-- One at the OFF cells of the pattern. -/
def off (e : Bool) (x y : ℤ) : ℤ := 1 - ((pat e x y).toNat : ℤ)

lemma off_far (e : Bool) (x y : ℤ) (h : 2 ≤ x ∨ x ≤ -2 ∨ 2 ≤ y ∨ y ≤ -2) : off e x y = 0 := by
  unfold off
  rw [pat_far e x y h]
  rfl

lemma count (t : ℕ) : countOn 641 (t + 2) =
    (2 * ((t : ℤ) + 2) + 1) ^ 2 - ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
      off (decide (t % 2 = 0)) ((i : ℤ) - 1) ((j : ℤ) - 1) := by
  set e := decide (t % 2 = 0) with he
  have h1 : countOn 641 (t + 2) = ∑ i ∈ Finset.range (2 * (1 + (t + 1)) + 1),
      ∑ j ∈ Finset.range (2 * (1 + (t + 1)) + 1),
        (1 - off e ((i : ℤ) - ((1 + (t + 1) : ℕ) : ℤ)) ((j : ℤ) - ((1 + (t + 1) : ℕ) : ℤ))) := by
    unfold countOn
    rw [show 1 + (t + 1) = t + 2 by omega]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [state_eq, ← he]
    unfold off
    ring
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 : ∀ x : ℤ, ∑ j ∈ Finset.range (2 * (1 + (t + 1)) + 1),
      off e x ((j : ℤ) - ((1 + (t + 1) : ℕ) : ℤ)) = ∑ j ∈ Finset.range 3, off e x ((j : ℤ) - 1) := by
    intro x
    have := shrink (fun y => off e x y) 1 (t + 1) (fun y hy => off_far e x y (by push_cast at hy; omega))
    simpa using this
  simp only [h2]
  have h3 := shrink (fun x => ∑ j ∈ Finset.range 3, off e x ((j : ℤ) - 1)) 1 (t + 1)
    (fun x hx => Finset.sum_eq_zero fun j _ => off_far e x _ (by push_cast at hx; omega))
  have h4 : ∑ i ∈ Finset.range (2 * (1 + (t + 1)) + 1), ∑ j ∈ Finset.range 3,
      off e ((i : ℤ) - ((1 + (t + 1) : ℕ) : ℤ)) ((j : ℤ) - 1) =
      ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, off e ((i : ℤ) - 1) ((j : ℤ) - 1) := by
    simpa using h3
  rw [h4]
  push_cast
  ring

lemma count_even (k : ℕ) : countOn 641 (2 * k + 2) = (4 * (k : ℤ) + 5) ^ 2 - 8 := by
  rw [count, show decide (2 * k % 2 = 0) = true by simp,
    show ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, off true ((i : ℤ) - 1) ((j : ℤ) - 1) = 8 by decide +kernel]
  push_cast; ring

lemma count_odd (k : ℕ) : countOn 641 (2 * k + 3) = (4 * (k : ℤ) + 7) ^ 2 - 9 := by
  rw [show 2 * k + 3 = (2 * k + 1) + 2 by ring, count,
    show decide ((2 * k + 1) % 2 = 0) = false from decide_eq_false (by omega),
    show ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, off false ((i : ℤ) - 1) ((j : ℤ) - 1) = 9 by decide +kernel]
  push_cast; ring

lemma c0 : countOn 641 0 = 1 := by decide +kernel
lemma c1 : countOn 641 1 = 4 := by decide +kernel

lemma a_even (k : ℕ) : a (2 * k + 2) = 16 * (k : ℤ) + 23 := by
  unfold a
  rw [show 2 * k + 2 + 1 = 2 * k + 3 by ring, count_odd, count_even]; ring

lemma a_odd (k : ℕ) : a (2 * k + 3) = 16 * (k : ℤ) + 33 := by
  unfold a
  rw [show 2 * k + 3 + 1 = 2 * (k + 1) + 2 by ring, count_even, count_odd]; push_cast; ring

lemma a0 : a 0 = 3 := by decide +kernel
lemma a1 : a 1 = 13 := by decide +kernel
lemma a2 : a 2 = 23 := by decide +kernel
lemma a3 : a 3 = 33 := by decide +kernel
lemma a4 : a 4 = 39 := by decide +kernel

lemma rec_shift (t : ℕ) : a (t + 5) = a (t + 4) + a (t + 3) - a (t + 2) := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 5 = 2 * (k + 1) + 3 by ring, a_odd,
      show 2 * k + 4 = 2 * (k + 1) + 2 by ring, a_even,
      show 2 * k + 3 = 2 * (k + 0) + 3 by ring, a_odd,
      show 2 * k + 2 = 2 * (k + 0) + 2 by ring, a_even]
    push_cast; ring
  · rw [show 2 * k + 1 + 5 = 2 * (k + 2) + 2 by ring, a_even,
      show 2 * k + 1 + 4 = 2 * (k + 1) + 3 by ring, a_odd,
      show 2 * k + 1 + 3 = 2 * (k + 1) + 2 by ring, a_even,
      show 2 * k + 1 + 2 = 2 * (k + 0) + 3 by ring, a_odd]
    push_cast; ring

lemma gf_expand (f : ℤ⟦X⟧) : f * ((1 - X) ^ 2 * (1 + X)) = f - C (1 : ℤ) * (f * X) - C (1 : ℤ) * (f * X ^ 2) + C (1 : ℤ) * (f * X ^ 3) := by
  have h3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
  have h4 : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4
  have h7 : (C (7 : ℤ) : ℤ⟦X⟧) = 7 := map_ofNat C 7
  have h10 : (C (10 : ℤ) : ℤ⟦X⟧) = 10 := map_ofNat C 10
  simp only [h3, h4, h7, h10, map_one]; ring

lemma num_eq : (3 + 10 * X + 7 * X ^ 2 - 4 * X ^ 4 : ℤ⟦X⟧) = C (3 : ℤ) + C (10 : ℤ) * X + C (7 : ℤ) * X ^ 2 - C (4 : ℤ) * X ^ 4 := by
  simp only [map_ofNat, map_one, one_mul]

lemma pow_even (k : ℕ) : (-1 : ℤ) ^ (2 * k + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
lemma pow_odd (k : ℕ) : (-1 : ℤ) ^ (2 * k + 3) = -1 := by rw [pow_add, pow_mul]; norm_num
lemma powq_even (k : ℕ) : (-1 : ℚ) ^ (2 * k + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
lemma powq_odd (k : ℕ) : (-1 : ℚ) ^ (2 * k + 3) = -1 := by rw [pow_add, pow_mul]; norm_num

lemma split2 (n : ℕ) (h : 1 < n) : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 :=
  ⟨(n - 2) / 2, by omega⟩

theorem result :
    (∀ n : ℕ, 1 < n → a n = 8 - (-1) ^ n + 8 * (n : ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 8 * (n : ℤ) + 7) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 8 * (n : ℤ) + 9) ∧
    (∀ n : ℕ, 4 < n → a n = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X)) =
      3 + 10 * X + 7 * X ^ 2 - 4 * X ^ 4) := by
  refine ⟨fun n hn => ?_, fun n hn h2 => ?_, fun n hn h2 => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl | rfl⟩ := split2 n hn
    · rw [a_even, pow_even]; push_cast; ring
    · rw [a_odd, pow_odd]; push_cast; ring
  · obtain ⟨k, rfl | rfl⟩ := split2 n hn
    · rw [a_even]; push_cast; ring
    · omega
  · obtain ⟨k, rfl | rfl⟩ := split2 n hn
    · omega
    · rw [a_odd]; push_cast; ring
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 5 := ⟨n - 5, by omega⟩
    exact rec_shift t
  · rw [gf_expand, num_eq]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | t
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a1, a2, a3, a4]
    · have h := rec_shift t
      rw [coeff_succ_mul_X, coeff_mk]
      simp only [if_pos (show 2 ≤ t + 5 by omega), show t + 5 - 2 = t + 3 by omega, if_pos (show 3 ≤ t + 5 by omega), show t + 5 - 3 = t + 2 by omega, show t + 5 - 1 = t + 4 by omega]
      simp
      linarith

end OMA.P_oeis_a273312_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a273312_c2.main :=
  OMA.P_oeis_a273312_c2.result
