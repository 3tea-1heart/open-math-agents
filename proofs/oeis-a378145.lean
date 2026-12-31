import OMAStatements.S_oeis_a378145

-- Credit: original formalization by @agchua. Shorter successor argument.
-- Source: OEIS A378145, conjectures of Werner Schulte.
-- F records powers of the Catalan series. For the second sum the two
-- contributions at adjacent indices combine to the Pascal weight k+1.
open OMA.S_oeis_a378145 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a378145.main := by
  have c : Cx = 1 + X * Cx ^ 2 := by
    ext (_ | n) <;> simp [Cx, sq, coeff_mul, coeff_one, catalan_succ', ↓coeff_succ_X_mul]
  let F g n m k := coeff n (g * Cx ^ m * (X * Cx) ^ k)
  have z {g n m k} (h : n < k) : F g n m k = 0 := by
    simp [F, mul_pow, mul_left_comm _ (X ^ k), coeff_X_pow_mul', h]
  have s {g n m k} : F g n (m + 1) k = F g n m k + F g n (m + 1) (k + 1) := by
    simp only [F, ← map_add]
    grind
  have e g n d m k (p : n < d + k) : F g n (m + 1) k = ∑ i ∈ range d, (i + m).choose i * F g n 0 (i + k) := by
    induction d generalizing m k with
    | zero => simp [z (by omega : n < k)]
    | succ d e =>
      induction m <;> rw [s, e _ (k + 1) (by omega), sum_range_succ']
      · simp; grind
      rename_i m q
      rw [q, sum_range_succ' (n := d)]
      simp [add_mul, sum_add_distrib, Nat.choose_succ_succ, ← add_assoc]
      grind
  constructor
  · rintro n k (_ | m) h i
    · omega
    have := e (1 + X * Cx) n (n - k + 1) m k (by omega)
    simp [T, F] at *
    rw [← this, ← coeff_X_pow_mul _ (m + 1)]
    ring_nf
  · intro n
    have w N : ∑ k ∈ range N, (1 + k / 2 : ℕ) * T n k = ∑ k ∈ range N, (k + 1) * F 1 n 0 k + ((N + 1) / 2 : ℕ) * F 1 n 0 N := by
      induction N with
      | zero => simp
      | succ N h =>
        rw [sum_range_succ, h, sum_range_succ]
        have : N / 2 + (N + 1) / 2 = N := by omega
        have : (N + 2) / 2 = N / 2 + 1 := by omega
        simp [T, F, add_mul, pow_succ' _ N]
        zify at *
        grind
    have p := e 1 n (n + 1) 1 0 (by omega)
    have r := congrArg (coeff (n + 1)) c
    rw [w, z (by simp)]
    simp [F, coeff_one, Nat.choose_succ_self_right, coeff_succ_X_mul] at *
    rw [← p, ← r]
    simp [Cx]
