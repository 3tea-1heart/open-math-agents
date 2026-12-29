import OMAReductions.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1

-- Proof oeis-a399572.R2.H1.R1.H1.R1.H2.R1.H1:
-- Uses the shift invariance F(c, a+c, b) = F(a, b, c) and the positivity identity
-- 3 * F(b+d, b, c) = b^3 + 2*c^3 + (b-c)^2*(2*b+c) + 3*(2*b^2*d+3*b*d^2+d^3+d*c^2+2*d^2*c+b*d*c)
-- to classify every positive solution as a consecutive Padovan triple (P_n, P_{n+2}, P_{n+1}).
-- For 300 < P_n <= 600 only n = 22 (351, 616, 465) and n = 23 (465, 816, 616) occur,
-- and neither yields a triangular value of a^2 + 2*b*c.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H1

private def pad : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => pad n + pad (n + 1)

private def F (a b c : ℤ) : ℤ :=
  a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 - (a * b ^ 2 + 3 * a * b * c + b * c ^ 2)

private lemma F_shift (a b c : ℤ) : F c (a + c) b = F a b c := by
  unfold F; ring

private lemma F_base_one {a b c : ℕ} (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hba : b ≤ a) (hF : F a b c = 1) : a = 1 ∧ b = 1 ∧ c = 1 := by
  let d : ℕ := a - b
  have hae : (a : ℤ) = (b : ℤ) + (d : ℤ) := by omega
  have hid : 3 * F (a : ℤ) (b : ℤ) (c : ℤ) =
      (b : ℤ) ^ 3 + 2 * (c : ℤ) ^ 3 + ((b : ℤ) - (c : ℤ)) ^ 2 * (2 * (b : ℤ) + (c : ℤ)) +
      3 * (2 * (b : ℤ) ^ 2 * (d : ℤ) + 3 * (b : ℤ) * (d : ℤ) ^ 2 + (d : ℤ) ^ 3 +
           (d : ℤ) * (c : ℤ) ^ 2 + 2 * (d : ℤ) ^ 2 * (c : ℤ) + (b : ℤ) * (d : ℤ) * (c : ℤ)) := by
    rw [hae]; unfold F; ring
  rw [hF] at hid
  have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
  have hc1 : (1 : ℤ) ≤ (c : ℤ) := by omega
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := by omega
  have hsq : 0 ≤ ((b : ℤ) - (c : ℤ)) ^ 2 * (2 * (b : ℤ) + (c : ℤ)) := by positivity
  have hdterm : 0 ≤ 3 * (2 * (b : ℤ) ^ 2 * (d : ℤ) + 3 * (b : ℤ) * (d : ℤ) ^ 2 + (d : ℤ) ^ 3 +
      (d : ℤ) * (c : ℤ) ^ 2 + 2 * (d : ℤ) ^ 2 * (c : ℤ) + (b : ℤ) * (d : ℤ) * (c : ℤ)) := by
    positivity
  have hbc3 : (b : ℤ) ^ 3 + 2 * (c : ℤ) ^ 3 ≤ 3 := by linarith
  have hb_eq : b = 1 := by nlinarith
  have hc_eq : c = 1 := by nlinarith
  have hd_eq : d = 0 := by
    subst hb_eq; subst hc_eq
    nlinarith
  exact ⟨by omega, hb_eq, hc_eq⟩

private lemma classify_F_one (s : ℕ) :
    ∀ a b c : ℕ, a + b + c = s → 0 < a → 0 < b → 0 < c → F a b c = 1 →
      ∃ n : ℕ, a = pad n ∧ c = pad (n + 1) ∧ b = pad (n + 2) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c hs ha hb hc hF
    by_cases hba : b ≤ a
    · obtain ⟨rfl, rfl, rfl⟩ := F_base_one ha hb hc hba hF
      exact ⟨0, rfl, rfl, rfl⟩
    · have hlt : b - a + c + a < s := by omega
      have hF' : F (↑(b - a) : ℤ) (c : ℤ) (a : ℤ) = 1 := by
        have h := F_shift (↑(b - a) : ℤ) (c : ℤ) (a : ℤ)
        have heq : (↑(b - a) : ℤ) + (a : ℤ) = (b : ℤ) := by omega
        rw [heq] at h
        linarith
      obtain ⟨n, h1, h2, h3⟩ := ih (b - a + c + a) hlt (b - a) c a rfl (by omega) hc ha hF'
      refine ⟨n + 1, h2, h3, ?_⟩
      change b = pad (n + 3)
      simp only [pad]
      omega

private lemma pad_pos (n : ℕ) : 0 < pad n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      change 0 < pad m + pad (m + 1)
      have := ih m (by omega)
      omega

private lemma pad_mono_from5 (n : ℕ) (h : 5 ≤ n) : pad n < pad (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 => decide
    | 6 => decide
    | m + 7 =>
      change pad (m + 4) + pad (m + 5) < pad (m + 5) + pad (m + 6)
      have h1 : pad (m + 6) = pad (m + 3) + pad (m + 4) := rfl
      have hp : 0 < pad (m + 3) := pad_pos (m + 3)
      omega

private lemma pad_range_300_600 (n : ℕ) (hlo : 300 < pad n) (hhi : pad n ≤ 600) :
    n = 22 ∨ n = 23 := by
  have hge22 : 22 ≤ n := by
    by_contra hlt
    have hvals : (List.range 22).all (fun i => decide (pad i ≤ 300)) = true := by decide
    have := decide_eq_true_eq.mp ((List.all_eq_true.mp hvals) n (List.mem_range.mpr (by omega)))
    omega
  have hlt24 : n < 24 := by
    by_contra hge
    have h24 : 600 < pad 24 := by decide
    have hmono : ∀ m, 24 ≤ m → pad 24 ≤ pad m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (pad_mono_from5 k (by omega)).le
    have := hmono n (by omega)
    omega
  omega

private lemma not_tri (t : ℕ) (h1 : t = 696081 ∨ t = 1221537) :
    ∀ k : ℕ, 2 * t ≠ k * (k + 1) := by
  intro k hk
  rcases h1 with rfl | rfl
  · by_cases hlt : k ≤ 1179
    · nlinarith
    · nlinarith
  · by_cases hlt : k ≤ 1562
    · nlinarith
    · nlinarith

end OMA.P_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H1

open OMA.P_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro a b c k hlo hhi ha hb hc _ _ _ hEq htri
  have hF : F (a : ℤ) (b : ℤ) (c : ℤ) = 1 := by
    have hz : (a : ℤ) ^ 3 + 2 * (a : ℤ) ^ 2 * (c : ℤ) + (a : ℤ) * (c : ℤ) ^ 2 +
        (b : ℤ) ^ 3 + (c : ℤ) ^ 3 =
        1 + (a : ℤ) * (b : ℤ) ^ 2 + 3 * (a : ℤ) * (b : ℤ) * (c : ℤ) + (b : ℤ) * (c : ℤ) ^ 2 := by
      exact_mod_cast hEq
    unfold F
    linarith
  obtain ⟨n, h1, h2, h3⟩ := classify_F_one (a + b + c) a b c rfl ha hb hc hF
  subst h1; subst h2; subst h3
  have hn := pad_range_300_600 n hlo hhi
  rcases hn with rfl | rfl
  · have ht : pad 22 ^ 2 + 2 * pad 24 * pad 23 = 696081 := by decide
    rw [ht] at htri
    exact False.elim (not_tri 696081 (Or.inl rfl) k htri)
  · have ht : pad 23 ^ 2 + 2 * pad 25 * pad 24 = 1221537 := by decide
    rw [ht] at htri
    exact False.elim (not_tri 1221537 (Or.inr rfl) k htri)
