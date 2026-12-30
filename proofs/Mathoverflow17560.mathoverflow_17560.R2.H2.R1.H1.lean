import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1

-- Step Mathoverflow17560.mathoverflow_17560.R2.H2.R1.H1
-- Credit: @duyeooo
-- Source: https://mathoverflow.net/questions/17560 (Alon Amit, question 3)

/-!
# A finite branch of MathOverflow 17560

For 2 ≤ n ≤ 301 with 3 ∤ n, set x = log n / log 3. If 2^x is a natural
number m, two exact comparisons between powers of 2 and 3 put strict
bounds on n in terms of m. The lower bound gives m < 37, leaving a
finite check. This proves only H1 of the split at 301.
-/

-- Raising both sides of a strict comparison to x > 0 preserves it.
private lemma compare_powers {a b x : ℝ} {m n p q : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x)
    (hm : a ^ x = m) (hn : b ^ x = n) (h : a ^ p < b ^ q) :
    m ^ p < n ^ q := by
  have h' := Real.rpow_lt_rpow (pow_nonneg ha p) h hx
  rw [← Real.rpow_pow_comm ha, ← Real.rpow_pow_comm hb, hm, hn] at h'
  exact_mod_cast h'

private lemma bound_base {m n a b p q : ℕ}
    (hn : n ≤ b) (h : m ^ p < n ^ q) (htop : b ^ q ≤ a ^ p) : m < a := by
  by_contra! hma
  exact h.not_ge ((Nat.pow_le_pow_left hn q).trans (htop.trans (Nat.pow_le_pow_left hma p)))

-- The exponents give 569/359 < log 3 / log 2 < 233/147.
-- No admissible pair in the finite rectangle meets both strict bounds.
private theorem finite_separation :
    ∀ m : Fin 37, ∀ n : Fin 302, 1 < n.val → ¬ 3 ∣ n.val →
      m.val ^ 569 < n.val ^ 359 → n.val ^ 147 < m.val ^ 233 → False := by
  decide +kernel

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1.H1 := by
  intro n hn hn301 hdiv m hm
  let x := Real.log n / Real.log 3
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx : 0 < x := div_pos (Real.log_pos hn') hlog
  have hthree : (3 : ℝ) ^ x = n := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm, div_mul_cancel₀ _ hlog.ne',
      Real.exp_log (by linarith)]
  have low : m ^ 569 < n ^ 359 := by
    apply compare_powers (by norm_num) (by norm_num) hx hm hthree
    exact_mod_cast (show (2 : ℕ) ^ 569 < 3 ^ 359 by decide +kernel)
  have high : n ^ 147 < m ^ 233 := by
    apply compare_powers (by norm_num) (by norm_num) hx hthree hm
    exact_mod_cast (show (3 : ℕ) ^ 147 < 2 ^ 233 by decide +kernel)
  have hm37 : m < 37 := bound_base hn301 low (by decide +kernel)
  have exclude := finite_separation ⟨m, hm37⟩ ⟨n, Nat.lt_succ_of_le hn301⟩
  dsimp only at exclude
  exact exclude hn hdiv low high
