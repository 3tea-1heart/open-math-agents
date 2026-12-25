import OMAReductions.R_oeis_a335653_R1_H2_R1

-- Step oeis-a335653.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a335653.R1.H2.R1
-- Credit: @Stewasev

private def checkDiv (p d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else checkDiv p (d + 1) fuel

private theorem checkDiv_sound {p d fuel : ℕ} (hd : 2 ≤ d)
    (h : checkDiv p d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero => simp [checkDiv] at h
  | succ fuel ih =>
    simp only [checkDiv] at h
    split_ifs at h with hlt hdvd
    · intro k hk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · intro k hk hkk hkdvd
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · rw [Nat.dvd_iff_mod_eq_zero] at hkdvd
        simp [hkdvd] at hdvd
      · exact ih (by omega) h k (by omega) hkk hkdvd

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && checkDiv p 2 100

private theorem isPrimeFast_sound {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hprime : p.minFac.Prime := Nat.minFac_prime (by omega)
  exact checkDiv_sound (by omega) h.2 p.minFac hprime.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd p)

private theorem xor_cancel_self (a b : ℕ) : (a ^^^ b) ^^^ a = b := by
  rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private def checkChunk (base : ℕ) : List ℕ → Bool
  | [] => true
  | j :: js =>
    (base == 186 || base == 221 || base == 278 || isPrimeFast ((2 * base + 1) ^^^ (2 ^ j))) &&
    checkChunk (base + 1) js

private theorem checkChunk_sound {base : ℕ} {js : List ℕ} (h : checkChunk base js = true) :
    ∀ n, base ≤ n → n < base + js.length →
      n ≠ 186 → n ≠ 221 → n ≠ 278 →
      ∃ p j : ℕ, p.Prime ∧ p ^^^ (2 * n + 1) = 2 ^ j := by
  induction js generalizing base with
  | nil => intro n h1 h2; simp at h2; omega
  | cons j js ih =>
    simp only [checkChunk, Bool.and_eq_true] at h
    intro n h1 h2 h186 h221 h278
    simp only [List.length_cons] at h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
    · have hp : isPrimeFast ((2 * base + 1) ^^^ (2 ^ j)) = true := by
        simpa [h186, h221, h278] using h.1
      exact ⟨(2 * base + 1) ^^^ (2 ^ j), j, isPrimeFast_sound hp, xor_cancel_self (2 * base + 1) (2 ^ j)⟩
    · exact ih h.2 n (by omega) (by omega) h186 h221 h278

private def c0 : List ℕ := [1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 1, 2, 2, 2, 1, 1, 2, 3, 4, 1, 1, 1, 1, 2, 2, 3, 3, 1, 1, 4, 3, 1, 1, 2, 1, 2, 4, 1, 1, 3, 1, 4, 10, 2, 4, 1, 2, 4, 2, 1, 1, 1, 1, 6, 3, 1, 4, 1, 2, 3, 3, 2, 1, 8, 1, 3, 4, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 4, 3, 1]
private def c1 : List ℕ := [1, 2, 1, 2, 2, 3, 11, 1, 1, 4, 5, 1, 13, 2, 1, 11, 2, 1, 1, 1, 3, 6, 3, 3, 1, 7, 4, 2, 7, 2, 1, 8, 1, 6, 5, 1, 11, 1, 1, 9, 7, 1, 2, 8, 1, 13, 8, 2, 9, 1, 1, 3, 2, 2, 1, 1, 2, 3, 10, 1, 1, 1, 2, 2, 2, 4, 7, 1, 4, 8, 3, 5, 1, 2, 1, 2, 2, 1, 2, 1]
private def c2 : List ℕ := [4, 3, 12, 5, 1, 4, 4, 2, 10, 1, 2, 10, 1, 4, 10, 1, 8, 1, 1, 3, 3, 2, 1, 3, 2, 3, 0, 1, 1, 2, 1, 2, 2, 5, 3, 1, 2, 8, 3, 1, 3, 1, 2, 5, 3, 1, 2, 6, 1, 8, 5, 1, 9, 2, 1, 13, 5, 1, 1, 6, 1, 0, 6, 2, 3, 1, 2, 3, 2, 1, 1, 1, 1, 5, 10, 2, 4, 2, 1, 4]
private def c3 : List ℕ := [5, 2, 1, 4, 1, 11, 4, 2, 1, 2, 1, 2, 2, 3, 9, 1, 3, 3, 8, 7, 1, 1, 2, 2, 6, 5, 3, 6, 2, 4, 8, 1, 1, 4, 3, 2, 2, 3, 0, 1, 1, 3, 8, 2, 1, 1, 2, 2, 4, 1, 2, 4, 1, 5, 10, 2, 3, 1, 1, 3, 3]

private theorem h_c0 : checkChunk 0 c0 = true := by decide
private theorem h_c1 : checkChunk 80 c1 = true := by decide
private theorem h_c2 : checkChunk 160 c2 = true := by decide
private theorem h_c3 : checkChunk 240 c3 = true := by decide

theorem OMA.solution : OMA.R_oeis_a335653_R1_H2_R1.H1 := by
  intro n hn _
  by_cases h186 : n = 186
  · subst h186; exact ⟨4194677, 22, by norm_num, by decide⟩
  by_cases h221 : n = 221
  · subst h221; exact ⟨33211, 15, by norm_num, by decide⟩
  by_cases h278 : n = 278
  · subst h278; exact ⟨2097709, 21, by norm_num, by decide⟩
  by_cases h0 : n < 80
  · exact checkChunk_sound h_c0 n (by omega) (by simpa [c0] using h0) h186 h221 h278
  by_cases h1 : n < 160
  · exact checkChunk_sound h_c1 n (by omega) (by simpa [c1] using h1) h186 h221 h278
  by_cases h2 : n < 240
  · exact checkChunk_sound h_c2 n (by omega) (by simpa [c2] using h2) h186 h221 h278
  · exact checkChunk_sound h_c3 n (by omega) (by simp [c3]; omega) h186 h221 h278
