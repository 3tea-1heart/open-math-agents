import OMAStatements.S_oeis_a396981

-- Source: https://oeis.org/A396981
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/30959
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387730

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

/-- At triangular columns the defining recurrence is the Stirling recurrence. -/
theorem triangular (n s : ℕ) :
    A n (T s) = Nat.stirlingFirst (n+s) s := by
  induction n generalizing s with
  | zero => simp [A.eq_1, Nat.stirlingFirst_self]
  | succ n ih =>
    induction s with
    | zero => simp [T_zero,A.eq_2]
    | succ s hs =>
      rw [A_rec, f_tri, show T (s+1) - (s+1) = T s by rw [T_succ]; omega, hs, ih,
        show n+1+(s+1)=n+(s+1)+1 by omega,Nat.stirlingFirst_succ_succ]
      rw [show n+1+s=n+(s+1) by omega]
      ring

/-- The whole triangularly shifted diagonal telescopes, starting at
any s at least k. Taking s=k proves Conjecture 3, and s=k+m proves 4. -/
theorem diagonal (n k s : ℕ) (h : k ≤ s) :
    ∑ j ∈ Icc s (s+n), A (s+n-j) (k+T j) = A n (T s+k+1) := by
  induction n generalizing s with
  | zero => simp [A.eq_1]
  | succ n ih =>
    have hf : f (T s+k+1) = s+1 := by rw [add_assoc];exact f_block s (k+1) (by omega) (by omega)
    have tail := ih (s+1) (by omega)
    rw [show s+1+n=s+(n+1) by omega] at tail
    rw [show Icc s (s+(n+1)) = insert s (Icc (s+1) (s+(n+1))) by ext i; simp;omega,
      sum_insert (by simp),tail, Nat.add_sub_cancel_left, Q_step n (T s+k+1) (by omega),
      Nat.add_sub_cancel,hf, T_succ, Nat.add_comm k (T s),
      show T s + s + 1 + k + 1 = T s + k + 1 + (s+1) by omega]

private theorem conj3 (n k : ℕ) :
    ∑ j ∈ Icc k n, A (n-j) (k+T j) = Nat.stirlingFirst (n+1) (k+1) := by
  by_cases h : k ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [diagonal m k k le_rfl,← T_succ,triangular,show m+(k+1)=k+m+1 by omega]
  · simp [Icc_eq_empty h,Nat.stirlingFirst_eq_zero_of_lt (show n+1 < k+1 by omega)]

end OMA.A396981Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a396981.main :=
  ⟨OMA.A396981Proof.conj2, OMA.A396981Proof.conj3⟩
