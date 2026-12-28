import OMAReductions.R_oeis_a006667_R1_H2_R1

namespace OMA.A006667Leaf
open OMA.S_oeis_a006667

def go (P Q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, x, pw =>
    if Q < pw ^ 4 then true
    else (!(decide (P ≤ pw)) || x != 32) && go P Q f (T x) (2 * pw)

theorem go_sound (n P Q : ℕ) : ∀ f j, go P Q f (T^[j] n) (2 ^ (j + 5)) = true →
    ∀ j', j ≤ j' → j' < j + f → P ≤ 2 ^ (j' + 5) → (2 ^ (j' + 5)) ^ 4 ≤ Q → T^[j'] n ≠ 32 := by
  intro f
  induction f with
  | zero => intro j _ j' h1 h2; omega
  | succ f ih =>
    intro j h j' h1 h2 hP hQ
    simp only [go] at h
    by_cases hq : Q < (2 ^ (j + 5)) ^ 4
    · have : (2 ^ (j + 5)) ^ 4 ≤ (2 ^ (j' + 5)) ^ 4 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) 4
      omega
    · rw [if_neg hq] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        bne_iff_ne, ne_eq] at h
      rcases (show j' = j ∨ j + 1 ≤ j' by omega) with rfl | h3
      · rcases h.1 with h0 | h0
        · exact absurd hP h0
        · exact h0
      · have e1 : T^[j + 1] n = T (T^[j] n) := Function.iterate_succ_apply' T j n
        have e2 : 2 ^ (j + 1 + 5) = 2 * 2 ^ (j + 5) := by ring
        have := ih (j + 1) (by rw [e1, e2]; exact h.2) j' h3 (by omega) hP hQ
        exact this

def chk : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, n => go (n * 6 ^ n) ((n * 6 ^ n) ^ 4 * (n + 1)) 1000 n 32 && chk f (n + 1)

theorem chk_sound : ∀ f a, chk f a = true → ∀ n, a ≤ n → n < a + f →
    go (n * 6 ^ n) ((n * 6 ^ n) ^ 4 * (n + 1)) 1000 n 32 = true := by
  intro f
  induction f with
  | zero => intro a _ n h1 h2; omega
  | succ f ih =>
    intro a h n h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases (show n = a ∨ a + 1 ≤ n by omega) with rfl | h3
    · exact h.1
    · exact ih (a + 1) h.2 n h3 (by omega)

set_option maxHeartbeats 0 in
theorem chkAll : chk 299 2 = true := by decide +kernel

theorem X : ∀ n j : ℕ, n ≤ 300 → 2 ≤ n → n * 6^n ≤ 2^(j+5) → (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 32 := by
  intro n j hn h2 hP hQ
  have hj : j < 1000 := by
    by_contra hc
    push Not at hc
    have a1 : n * 6 ^ n ≤ 300 * 6 ^ 300 :=
      Nat.mul_le_mul hn (Nat.pow_le_pow_right (by norm_num) hn)
    have a2 : (n * 6 ^ n) ^ 4 * (n + 1) ≤ (300 * 6 ^ 300) ^ 4 * 301 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left a1 4) (by omega)
    have a3 : (300 * 6 ^ 300) ^ 4 * 301 < 2 ^ 4020 := by decide +kernel
    have a4 : 2 ^ 4020 ≤ (2 ^ (j + 5)) ^ 4 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hg := chk_sound 299 2 chkAll n h2 (by omega)
  exact go_sound n _ _ 1000 0 (by simpa using hg) j (by omega) (by omega) hP hQ

end OMA.A006667Leaf

theorem OMA.solution : OMA.R_oeis_a006667_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a006667_R1_H2_R1.H1
  exact OMA.A006667Leaf.X
