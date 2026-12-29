import OMAStatements.S_oeis_a193655

-- Upstream: formal-conjectures statements/oeis-a193655.lean:0 (declaration OMA.S_oeis_a193655.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a193655 PowerSeries Finset

-- Convolution with r converts any weight into a first-order recurrence.
private def B (f : ℕ → ℚ) (n : ℕ) := ∑ k ∈ range (n+1), f k * r (n-k)

private theorem nextB (f : ℕ → ℚ) (n : ℕ) :
    B f (n+1) = 2*B f n + f (n+1) - f n := by
  have shift : (∑ k ∈ range n, f k * r (n+1-k)) = 2 * ∑ k ∈ range n, f k * r (n-k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    obtain ⟨j,h⟩ : ∃ j, n-k=j+1 := ⟨n-k-1, by omega⟩
    rw [show n+1-k = j+2 by omega, h]
    simp [r, pow_succ]
    ring
  unfold B
  rw [sum_range_succ, sum_range_succ, sum_range_succ (n := n), shift]
  simp [r]
  ring

private theorem roundEntry (n k : ℕ) :
    (p n k : ℚ) = (n+1 : ℚ)*(n+2)/2 + (n+1 : ℚ)/2*k
      + (1+(-1 : ℚ)^n)/8*(1-(-1 : ℚ)^k) := by
  have parity (j : ℕ) : (-1 : ℚ)^j = 1 - 2*(((j%2) : ℕ) : ℚ) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one j with h|h
      · rw [h, show (j+1)%2 = 1 by omega]; norm_num
      · rw [h, show (j+1)%2 = 0 by omega]; norm_num
  have eq : 2*p n k = (n+1)*(n+k+2) + (n+1)%2*(k%2) := by
    have e : ((n+1)*(n+k+2))%2 = (n+1)%2*(k%2) := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one (n+1) with h|h <;> rw [h] <;> simp <;> omega
    rw [← e]
    unfold p
    omega
  have h := congrArg (Nat.cast : ℕ → ℚ) eq
  rw [parity, parity]
  rcases Nat.mod_two_eq_zero_or_one n with he|he
  · rw [show (n+1)%2 = 1 by omega] at h
    rw [he]
    push_cast at h ⊢
    linear_combination h/2
  · rw [show (n+1)%2 = 0 by omega] at h
    rw [he]
    push_cast at h ⊢
    linear_combination h/2

private theorem closed (n : ℕ) :
    (a n : ℚ) = (n+1 : ℚ)*(n+2)/2*2^n + (n+1 : ℚ)/2*(2^n-1)
      + (1+(-1 : ℚ)^n)/8*(2^n - (2^n+2*(-1)^n)/3) := by
  have values : B (fun _ => 1) n = 2^n ∧ B (fun k => k) n = 2^n-1 ∧
      B (fun k => (-1)^k) n = (2^n+2*(-1)^n)/3 := by
    induction n with
    | zero => norm_num [B, r]
    | succ j ih =>
      simp only [nextB, ih.1, ih.2.1, ih.2.2, pow_succ, Nat.cast_add, Nat.cast_one]
      constructor
      · ring
      constructor <;> ring
  rw [← values.1, ← show B (fun k => k) n = B (fun _ => 1) n-1 by rw [values.1,values.2.1],
    show B (fun _ => 1) n - (B (fun _ => 1) n+2*(-1)^n)/3 =
      B (fun _ => 1) n - B (fun k => (-1)^k) n by rw [values.1,values.2.2]]
  simp only [a, B, Nat.cast_sum, Nat.cast_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [roundEntry]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a193655.main := by
  ext (_|_|_|_|_|_|_|k) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C,
      coeff_X, coeff_one, ← map_ofNat (C : ℚ →+* _), closed] <;> ring
