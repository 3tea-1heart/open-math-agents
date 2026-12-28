import OMAReductions.R_oeis_a293142_R1_H1_R1

/-!
A rotation with its single `1` in position `j` has value `3 ^ n - 1 - 3 ^ j`.
For even `n`, position `1` gives the difference of squares `3 ^ n - 4`.
For odd `n`, some position makes the value divisible by `5`.
-/

namespace A293142

lemma value (j k : ℕ) :
    Nat.ofDigits 3 (List.replicate j 2 ++ 1 :: List.replicate k 2) + 1 + 3 ^ j =
      3 ^ (j + k + 1) := by
  induction j with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_zero, List.nil_append, Nat.ofDigits_cons, List.replicate_succ,
        pow_zero, zero_add] at ih ⊢
      have twos : ∀ m, Nat.ofDigits 3 (List.replicate m 2) + 1 = 3 ^ m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
          omega
      have := twos k
      rw [pow_succ, pow_succ]
      omega
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, pow_succ,
      show j + 1 + k + 1 = j + k + 1 + 1 by omega, pow_succ]
    omega

lemma shape (l : List ℕ) (hd : ∀ d ∈ l, d = 1 ∨ d = 2) (hc : l.count 1 = 1) :
    ∃ a b, l = List.replicate a 2 ++ 1 :: List.replicate b 2 := by
  have twos : ∀ w : List ℕ, (∀ d ∈ w, d = 1 ∨ d = 2) → w.count 1 = 0 →
      w = List.replicate w.length 2 := by
    intro w hw h0
    refine List.eq_replicate_iff.mpr ⟨rfl, fun d hdm => ?_⟩
    rcases hw d hdm with rfl | rfl
    · exact absurd hdm (List.count_eq_zero.mp h0)
    · rfl
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    have ht : ∀ x ∈ l, x = 1 ∨ x = 2 := fun x hx => hd x (List.mem_cons_of_mem d hx)
    rcases hd d List.mem_cons_self with rfl | rfl
    · refine ⟨0, l.length, ?_⟩
      simp only [List.count_cons_self, Nat.add_eq_right] at hc
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and]
      exact twos l ht hc
    · simp only [List.count_cons, show (2 == 1) = false from rfl, Bool.false_eq_true, if_false,
        add_zero] at hc
      obtain ⟨a, b, h⟩ := ih ht hc
      exact ⟨a + 1, b, by rw [List.replicate_succ, List.cons_append, ← h]⟩

lemma place (a b j : ℕ) (hj : j ≤ a + b) :
    ∃ i < a + b + 1, (List.replicate a 2 ++ 1 :: List.replicate b 2).rotate i =
      List.replicate j 2 ++ 1 :: List.replicate (a + b - j) 2 := by
  let w := List.replicate a 2 ++ 1 :: List.replicate b 2
  have hlen : w.length = a + b + 1 := by simp [w]; omega
  have h0 : w.rotate a = 1 :: List.replicate (a + b) 2 := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    simp [w, List.replicate_append_replicate, add_comm]
  by_cases hz : j = 0
  · subst hz
    exact ⟨a, by omega, by simpa using h0⟩
  · refine ⟨(a + (a + b + 1 - j)) % (a + b + 1), Nat.mod_lt _ (by omega), ?_⟩
    change w.rotate _ = _
    rw [← hlen, List.rotate_mod, hlen, ← List.rotate_rotate, h0,
      List.rotate_eq_drop_append_take (by simp)]
    have : a + b + 1 - j = (a + b - j) + 1 := by omega
    rw [this, List.drop_succ_cons, List.take_succ_cons, List.drop_replicate, List.take_replicate]
    congr 2
    · omega
    · congr 1
      omega

lemma pow5 (m : ℕ) : 3 ^ m % 5 = 3 ^ (m % 4) % 5 := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  simp

lemma divisor (n j V : ℕ) (hl : 13 ≤ n) (hv : V + 1 + 3 ^ j = 3 ^ n)
    (hcase : (Even n ∧ j = 1) ∨ (Odd n ∧ j ≤ 3 ∧ 3 ^ n % 5 = (3 ^ j + 1) % 5)) :
    ∃ q : ℕ, 2 ≤ q ∧ q < V ∧ q ∣ V := by
  rcases hcase with ⟨⟨m, hm⟩, rfl⟩ | ⟨_, hj, h5⟩
  · have hm6 : 6 ≤ m := by omega
    have hX : 729 ≤ 3 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm6)
    have hsq : 3 ^ n = 3 ^ m * 3 ^ m := by rw [hm, pow_add]
    generalize 3 ^ m = X at hX hsq
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 2 := ⟨X - 2, by omega⟩
    have hV : V = Y * (Y + 4) := by
      rw [hsq] at hv
      have : (Y + 2) * (Y + 2) = Y * (Y + 4) + 4 := by ring
      simp only [pow_one] at hv
      omega
    refine ⟨Y, by omega, ?_, ⟨Y + 4, hV⟩⟩
    rw [hV]
    nlinarith
  · have hbig : 3 ^ 13 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hl
    have hsm : 3 ^ j ≤ 27 := Nat.pow_le_pow_right (by norm_num) hj
    norm_num at hbig
    refine ⟨5, by norm_num, by omega, ?_⟩
    omega

end A293142

open A293142

theorem OMA.solution : OMA.R_oeis_a293142_R1_H1_R1.H1 := by
  intro l hl hd hc
  obtain ⟨a, b, rfl⟩ := shape l hd hc
  set n := a + b + 1 with hn
  have hlen : (List.replicate a 2 ++ 1 :: List.replicate b 2).length = n := by simp [hn]; omega
  rw [hlen] at hl ⊢
  obtain ⟨j, hj, hcase⟩ : ∃ j ≤ 3,
      (Even n ∧ j = 1) ∨ (Odd n ∧ j ≤ 3 ∧ 3 ^ n % 5 = (3 ^ j + 1) % 5) := by
    rcases Nat.even_or_odd n with he | ho
    · exact ⟨1, by norm_num, Or.inl ⟨he, rfl⟩⟩
    · obtain ⟨m, hm⟩ := id ho
      rw [pow5 n]
      have : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases this with h | h
      · exact ⟨3, le_rfl, Or.inr ⟨ho, le_rfl, by rw [h]; norm_num⟩⟩
      · exact ⟨0, by norm_num, Or.inr ⟨ho, by norm_num, by rw [h]; norm_num⟩⟩
  obtain ⟨i, hi, h⟩ := place a b j (by omega)
  refine ⟨i, hi, divisor n j _ hl ?_ hcase⟩
  rw [h]
  have := value j (a + b - j)
  rwa [show j + (a + b - j) + 1 = n by omega] at this
