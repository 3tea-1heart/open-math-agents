import OMAStatements.S_oeis_a396981

namespace OMA.A396981Proof

open OMA.S_oeis_a396981 Finset

private def T (j : ℕ) : ℕ := j * (j + 1) / 2

private theorem T_zero : T 0 = 0 := rfl

private theorem T_succ (j : ℕ) : T (j + 1) = T j + j + 1 := by
  unfold T
  have : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
  rw [this]; omega

private theorem T_pred {j : ℕ} (hj : 1 ≤ j) : T j = T (j - 1) + j := by
  have := T_succ (j - 1)
  rw [Nat.sub_add_cancel hj] at this
  omega

private theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem T_ge : ∀ K, K ≤ T K
  | 0 => le_rfl
  | k + 1 => by rw [T_succ]; omega

private theorem exT (k : ℕ) : ∃ s : ℕ, k ≤ s * (s + 1) / 2 :=
  ⟨2 * k, by rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith⟩

private theorem f_spec (k : ℕ) : k ≤ T (f k) := Nat.find_spec (exT k)

private theorem f_min {k t : ℕ} (h : t < f k) : T t < k :=
  Nat.lt_of_not_ge (Nat.find_min (exT k) h)

private theorem f_eq {k s : ℕ} (h1 : k ≤ T s) (h2 : ∀ t, t < s → T t < k) : f k = s :=
  le_antisymm (Nat.find_min' (exT k) h1)
    (le_of_not_gt fun h => (h2 _ h).not_ge (f_spec k))

private theorem f_block (s r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ s + 1) : f (T s + r) = s + 1 :=
  f_eq (by rw [T_succ]; omega) fun t ht => by
    have := T_mono (show t ≤ s by omega); omega

private theorem f_tri : ∀ j, f (T j) = j
  | 0 => f_eq le_rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  | j + 1 => by rw [T_succ, add_assoc]; exact f_block j (j + 1) (by omega) le_rfl

private theorem decomp {K : ℕ} (hK : 1 ≤ K) : ∃ s r, 1 ≤ r ∧ r ≤ s + 1 ∧ K = T s + r := by
  have hf : 1 ≤ f K := by
    by_contra h
    have := f_spec K
    rw [show f K = 0 by omega, T_zero] at this
    omega
  have := f_min (k := K) (t := f K - 1) (by omega)
  have := f_spec K
  have := T_pred hf
  exact ⟨f K - 1, K - T (f K - 1), by omega, by omega, by omega⟩

private theorem A_rec (n K : ℕ) : A (n + 1) K = A (n + 1) (K - f K) + (n + f K) * A n K := by
  cases K with
  | zero =>
    have h0 : f 0 = 0 := f_tri 0
    cases n <;> simp [A.eq_1, A.eq_2, h0]
  | succ k => exact A.eq_3 n k

private theorem A_one (K : ℕ) : A 1 K = K := by
  induction K using Nat.strong_induction_on with
  | h K ih =>
    rcases K with _ | k
    · exact A.eq_2 0
    · obtain ⟨s, r, hr1, hr2, hs⟩ := decomp (Nat.succ_pos k)
      have hf : f (k + 1) = s + 1 := by rw [← Nat.succ_eq_add_one, hs]; exact f_block s r hr1 hr2
      have := T_ge s
      have hA : A 1 (k + 1) = A 1 (k + 1 - f (k + 1)) + (0 + f (k + 1)) * A 0 (k + 1) := A_rec 0 (k + 1)
      rw [hf, A.eq_1, ih (k + 1 - (s + 1)) (by omega)] at hA
      omega

private theorem Q_step (n : ℕ) : ∀ K, 1 ≤ K → A (n + 1) K = A (n + 1) (K - 1) + A n (K + f K) := by
  induction n with
  | zero => intro K hK; show A 1 K = A 1 (K - 1) + A 0 (K + f K); rw [A_one, A_one, A.eq_1]; omega
  | succ n ihn =>
    intro K
    induction K using Nat.strong_induction_on with
    | h K ihK =>
      intro hK
      obtain ⟨s, r, hr1, hr2, hKsr⟩ := decomp hK
      have := T_ge s
      have hf : f K = s + 1 := by rw [hKsr]; exact f_block s r hr1 hr2
      have hf2 : f (K + (s + 1)) = s + 2 := by
        rw [show K + (s + 1) = T (s + 1) + r by rw [T_succ]; omega]
        exact f_block (s + 1) r hr1 (by omega)
      have e1 := A_rec (n + 1) K
      have e2 := ihn K hK
      have e3 := A_rec n (K + (s + 1))
      rw [hf] at e1 e2 ⊢
      rw [hf2, show K + (s + 1) - (s + 2) = K - 1 by omega] at e3
      rcases Nat.lt_or_ge r 2 with hr | hr
      · have e4 := A_rec (n + 1) (K - 1)
        have hf3 : f (K - 1) = s := by rw [show K - 1 = T s by omega, f_tri]
        rw [hf3, show K - 1 - s = K - (s + 1) by omega] at e4
        rw [e1, e2, e3, e4]; ring
      · have hs : 1 ≤ s := by omega
        have e4 := A_rec (n + 1) (K - 1)
        have hf3 : f (K - 1) = s + 1 := by
          rw [show K - 1 = T s + (r - 1) by omega]
          exact f_block s (r - 1) (by omega) (by omega)
        rw [hf3, show K - 1 - (s + 1) = K - (s + 1) - 1 by omega] at e4
        have := T_pred hs
        have hf4 : f (K - (s + 1)) = s := by
          have := f_block (s - 1) (r - 1) (by omega) (by omega)
          rwa [show T (s - 1) + (r - 1) = K - (s + 1) by omega, show s - 1 + 1 = s by omega] at this
        have e5 := ihK (K - (s + 1)) (by omega) (by omega)
        rw [hf4, show K - (s + 1) + s = K - 1 by omega] at e5
        rw [e1, e2, e3, e4, e5]; ring

private theorem conj2 (n k : ℕ) (hn : 1 ≤ n) : A n k = ∑ j ∈ Icc 1 k, A (n - 1) (j + f j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp [A.eq_2]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih, Q_step m (k + 1) (by omega), Nat.add_sub_cancel]

private theorem sum_shift (g : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Icc (a + 1) (b + 1), g (j - 1) = ∑ j ∈ Icc a b, g j := by
  rw [← map_add_right_Icc, sum_map]; simp

private def S (n k : ℕ) : ℕ := ∑ j ∈ Icc k n, A (n - j) (k + T j)

private theorem L0 (n : ℕ) : S (n + 1) 0 = (n + 1) * S n 0 := by
  unfold S
  rw [show Icc 0 (n + 1) = insert 0 (Icc 1 (n + 1)) by ext j; simp; omega,
    sum_insert (by simp), Nat.sub_zero, zero_add, T_zero, A.eq_2, zero_add,
    sum_Icc_succ_top (by omega), show n + 1 - (n + 1) = 0 by omega, A.eq_1]
  have key : ∀ j ∈ Icc 1 n, A (n + 1 - j) (0 + T j) =
      A (n - (j - 1)) (0 + T (j - 1)) + n * A (n - j) (0 + T j) := fun j hj => by
    rw [mem_Icc] at hj
    have := T_pred hj.1
    have h1 := A_rec (n - j) (T j)
    rw [f_tri, show n - j + 1 = n + 1 - j by omega, show T j - j = T (j - 1) by omega,
      show n - j + j = n by omega] at h1
    simpa only [zero_add, show n - (j - 1) = n + 1 - j by omega] using h1
  have hsh := sum_shift (fun i => A (n - i) (0 + T i)) 0 n
  rw [sum_Icc_succ_top (by omega), show n - (n + 1 - 1) = 0 by omega, A.eq_1] at hsh
  rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, add_right_comm]
  simp only [Nat.zero_add] at hsh
  have h0 : n * ∑ j ∈ Icc 1 n, A (n - j) (0 + T j) = n * ∑ j ∈ Icc 0 n, A (n - j) (0 + T j) := by
    rw [show Icc 0 n = insert 0 (Icc 1 n) by ext j; simp; omega, sum_insert (by simp), Nat.sub_zero,
      zero_add, T_zero]
    cases n <;> simp [A.eq_2]
  rw [h0]
  simp only [zero_add] at *
  rw [← hsh]; ring

private theorem L1 (n k : ℕ) : S (n + 1) (k + 1) = S n k + (n + 1) * S n (k + 1) := by
  by_cases hkn : k ≤ n
  · unfold S
    rw [sum_Icc_succ_top (by omega), show n + 1 - (n + 1) = 0 by omega, A.eq_1]
    have key : ∀ j ∈ Icc (k + 1) n, A (n + 1 - j) (k + 1 + T j) =
        A (n - (j - 1)) (k + T (j - 1)) + (n + 1) * A (n - j) (k + 1 + T j) := fun j hj => by
      rw [mem_Icc] at hj
      have := T_pred (show 1 ≤ j by omega)
      have hf : f (k + 1 + T j) = j + 1 := by
        rw [show k + 1 + T j = T j + (k + 1) by omega]
        exact f_block j (k + 1) (by omega) (by omega)
      have h1 := A_rec (n - j) (k + 1 + T j)
      rw [hf, show n - j + 1 = n + 1 - j by omega, show k + 1 + T j - (j + 1) = k + T (j - 1) by omega,
        show n - j + (j + 1) = n + 1 by omega] at h1
      rwa [show n - (j - 1) = n + 1 - j by omega]
    rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, add_right_comm,
      ← sum_shift (fun i => A (n - i) (k + T i)) k n, sum_Icc_succ_top (by omega),
      show n - (n + 1 - 1) = 0 by omega, A.eq_1]
  · simp [S, Icc_eq_empty (show ¬ k + 1 ≤ n + 1 by omega), Icc_eq_empty (show ¬ k ≤ n by omega),
      Icc_eq_empty (show ¬ k + 1 ≤ n by omega)]

private theorem conj3 (n k : ℕ) : S n k = Nat.stirlingFirst (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [S, A.eq_1] using (Nat.stirlingFirst_self 1).symm
    | succ k => simp [S, Nat.stirlingFirst_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ n ih =>
    cases k with
    | zero => rw [L0, ih 0, Nat.stirlingFirst_succ_succ (n + 1) 0]; simp
    | succ k => rw [L1, ih k, ih (k + 1), Nat.stirlingFirst_succ_succ (n + 1) (k + 1)]; ring

end OMA.A396981Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a396981.main :=
  ⟨OMA.A396981Proof.conj2, OMA.A396981Proof.conj3⟩
