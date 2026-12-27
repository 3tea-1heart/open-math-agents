import OMAReductions.R_oeis_a056888_R1_H2_R1

-- Step oeis-a056888.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a056888.R1.H2.R1
-- Credit: @bdolan02
-- Reduction oeis-a056888.R1.H2.R1 by @walterreade; fuelled digit-recursion certificate
-- pattern adapted from @Briggs599 (PR #346552, oeis-a056888.R1.H3), accelerated via
-- base-10 divide-and-conquer splitting on powers of 10^12.
-- H1 := ∀ k : ℕ, 1200 ≤ k → k ≤ 1500 → 891 < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

namespace A056888H1Aux

/-- Number of nonzero base-10 digits of `m`. -/
def nz (m : ℕ) : ℕ :=
  ((Nat.digits 10 m).filter (fun x => x != 0)).length

lemma nz_zero : nz 0 = 0 := by
  simp [nz]

lemma nz_step {m : ℕ} (hm : m ≠ 0) :
    nz m = (if m % 10 != 0 then 1 else 0) + nz (m / 10) := by
  unfold nz
  rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.filter_cons]
  cases h : (m % 10 != 0) <;> simp [Nat.add_comm]

/-- Fuelled count of at most `f` nonzero base-10 digits of `m`. -/
def nzf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m = 0 then 0 else (if m % 10 != 0 then 1 else 0) + nzf f (m / 10)

lemma nzf_sound : ∀ f m : ℕ, m < 10 ^ f → nzf f m = nz m := by
  intro f
  induction f with
  | zero =>
    intro m h
    have hm : m = 0 := by simpa using h
    subst hm
    simp [nzf, nz_zero]
  | succ f ih =>
    intro m h
    by_cases hm : m = 0
    · subst hm
      simp [nzf, nz_zero]
    · rw [nz_step hm]
      simp only [nzf, hm, if_false]
      have hlt : m / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]
        exact h
      rw [ih (m / 10) hlt]

lemma nz_mod_div : ∀ k m : ℕ, nz (m % 10 ^ k) + nz (m / 10 ^ k) = nz m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp [Nat.mod_one, nz_zero]
  | succ k ih =>
    intro m
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ, mul_comm]
    have hmod10 : (m % 10 ^ (k + 1)) % 10 = m % 10 := by
      rw [hpow]
      exact Nat.mod_mod_of_dvd m (dvd_mul_right 10 (10 ^ k))
    have hdiv10 : (m % 10 ^ (k + 1)) / 10 = (m / 10) % 10 ^ k := by
      set B := 10 ^ k
      have hB : 0 < B := pow_pos (by norm_num) k
      have hdm : m = 10 * B * (m / (10 * B)) + m % (10 * B) :=
        (Nat.div_add_mod m (10 * B)).symm
      have hrlt : m % (10 * B) < 10 * B := Nat.mod_lt m (by omega)
      have hrdiv : (m % (10 * B)) / 10 < B :=
        (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by omega)
      have hmd : m / 10 = B * (m / (10 * B)) + (m % (10 * B)) / 10 := by
        conv_lhs => rw [hdm]
        rw [show 10 * B * (m / (10 * B)) = 10 * (B * (m / (10 * B))) by ring,
          Nat.mul_add_div (by norm_num)]
      rw [hpow, hmd, Nat.mul_add_mod, Nat.mod_eq_of_lt hrdiv]
    have hdiv : m / 10 ^ (k + 1) = (m / 10) / 10 ^ k := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
    by_cases h0 : m % 10 ^ (k + 1) = 0
    · have hm10 : m % 10 = 0 := by rw [← hmod10, h0]
      have hq0 : (m / 10) % 10 ^ k = 0 := by rw [← hdiv10, h0]
      rw [h0, nz_zero, zero_add, hdiv]
      by_cases hm : m = 0
      · subst hm; simp [nz_zero]
      · rw [nz_step hm, hm10]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        have := ih (m / 10)
        rw [hq0, nz_zero, zero_add] at this
        exact this
    · have hm : m ≠ 0 := by
        intro h; subst h; simp at h0
      rw [nz_step h0, nz_step hm, hmod10, hdiv10, hdiv, Nat.add_assoc, ih (m / 10)]

/-- `10 ^ (12 * 2 ^ d)` computed by repeated squaring. -/
def p10 : ℕ → ℕ
  | 0 => 10 ^ 12
  | d + 1 => p10 d * p10 d

lemma p10_eq (d : ℕ) : p10 d = 10 ^ (12 * 2 ^ d) := by
  induction d with
  | zero => norm_num [p10]
  | succ d ih =>
    rw [p10, ih, ← pow_add]
    congr 1
    ring

/-- Divide-and-conquer nonzero base-10 digit counter for `m < 10 ^ (12 * 2 ^ d)`. -/
def nzDC : ℕ → ℕ → ℕ
  | 0, m => nzf 12 m
  | d + 1, m =>
    if m = 0 then 0
    else
      let B := p10 d
      nzDC d (m % B) + nzDC d (m / B)

lemma nzDC_sound : ∀ d m : ℕ, m < 10 ^ (12 * 2 ^ d) → nzDC d m = nz m := by
  intro d
  induction d with
  | zero =>
    intro m hm
    exact nzf_sound 12 m (by simpa using hm)
  | succ d ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [nzDC, nz_zero]
    · simp only [nzDC, h0, if_false, p10_eq]
      have hBpos : 0 < 10 ^ (12 * 2 ^ d) := pow_pos (by norm_num) _
      have hmod : m % 10 ^ (12 * 2 ^ d) < 10 ^ (12 * 2 ^ d) := Nat.mod_lt m hBpos
      have hmul : 10 ^ (12 * 2 ^ (d + 1)) = 10 ^ (12 * 2 ^ d) * 10 ^ (12 * 2 ^ d) := by
        rw [← pow_add]
        congr 1
        ring
      have hdiv : m / 10 ^ (12 * 2 ^ d) < 10 ^ (12 * 2 ^ d) :=
        Nat.div_lt_of_lt_mul (hmul ▸ hm)
      rw [ih _ hmod, ih _ hdiv, nz_mod_div]

/-- Check `891 < nzDC 7 (9 ^ (a + j))` for `n` consecutive exponents starting from `cur = 9 ^ a`. -/
def chkRun : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, cur => decide (891 < nzDC 7 cur) && chkRun n (9 * cur)

lemma chkRun_sound : ∀ n a : ℕ, chkRun n (9 ^ a) = true →
    ∀ j : ℕ, j < n → 891 < nzDC 7 (9 ^ (a + j)) := by
  intro n
  induction n with
  | zero =>
    intro _ _ j hj
    omega
  | succ n ih =>
    intro a h j hj
    simp only [chkRun, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hpow : 9 * 9 ^ a = 9 ^ (a + 1) := by rw [pow_succ, mul_comm]
      rw [hpow] at h
      have hstep := ih (a + 1) h.2 j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

theorem c0 : chkRun 50 (9 ^ 1200) = true := by decide +kernel
theorem c1 : chkRun 50 (9 ^ 1250) = true := by decide +kernel
theorem c2 : chkRun 50 (9 ^ 1300) = true := by decide +kernel
theorem c3 : chkRun 50 (9 ^ 1350) = true := by decide +kernel
theorem c4 : chkRun 50 (9 ^ 1400) = true := by decide +kernel
theorem c5 : chkRun 51 (9 ^ 1450) = true := by decide +kernel

lemma pow_nine_lt (k : ℕ) (hk1 : 1200 ≤ k) (hk2 : k ≤ 1500) :
    9 ^ k < 10 ^ (12 * 2 ^ 7) :=
  lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega))

lemma all_gt (k : ℕ) (hk1 : 1200 ≤ k) (hk2 : k ≤ 1500) :
    891 < nzDC 7 (9 ^ k) := by
  rcases Nat.lt_or_ge k 1250 with h0 | h0
  · simpa [show 1200 + (k - 1200) = k by omega] using chkRun_sound 50 1200 c0 (k - 1200) (by omega)
  rcases Nat.lt_or_ge k 1300 with h1 | h1
  · simpa [show 1250 + (k - 1250) = k by omega] using chkRun_sound 50 1250 c1 (k - 1250) (by omega)
  rcases Nat.lt_or_ge k 1350 with h2 | h2
  · simpa [show 1300 + (k - 1300) = k by omega] using chkRun_sound 50 1300 c2 (k - 1300) (by omega)
  rcases Nat.lt_or_ge k 1400 with h3 | h3
  · simpa [show 1350 + (k - 1350) = k by omega] using chkRun_sound 50 1350 c3 (k - 1350) (by omega)
  rcases Nat.lt_or_ge k 1450 with h4 | h4
  · simpa [show 1400 + (k - 1400) = k by omega] using chkRun_sound 50 1400 c4 (k - 1400) (by omega)
  simpa [show 1450 + (k - 1450) = k by omega] using chkRun_sound 51 1450 c5 (k - 1450) (by omega)

end A056888H1Aux

theorem OMA.solution : OMA.R_oeis_a056888_R1_H2_R1.H1 := by
  intro k hk1 hk2
  have hgt := A056888H1Aux.all_gt k hk1 hk2
  rw [A056888H1Aux.nzDC_sound 7 (9 ^ k) (A056888H1Aux.pow_nine_lt k hk1 hk2)] at hgt
  exact hgt
