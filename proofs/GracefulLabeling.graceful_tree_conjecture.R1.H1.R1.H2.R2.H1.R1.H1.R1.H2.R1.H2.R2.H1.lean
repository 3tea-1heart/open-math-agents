import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R2

/-
Proof of GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R2.H1.
Explicit closed-form graceful / near-graceful labeling for spiders with `a` legs of length 1,
`b` legs of length 2 (even `b > 0`), and `c` legs of length 3:
- When `b + c` is odd, a 6-block apex-zero graceful labeling labels `S(2^b, 3^c)` into
  `[0, m0]` (`m0 = 2b + 3c`), and the `a` pendant leaves take `m0 + 1 .. m0 + a`.
- When `b` is even (`b > 0`) and `c` is even, shifting `S(2^(b-1), 3^c)` by `+1` puts the center
  at `1` and vertices in `[1, m0 - 1]`; attaching the last 2-leg as `(m0, 0)` realizes differences
  `m0 - 1` and `m0` within `[0, m0]`, and the `a` pendant leaves take `m0 + 2 .. m0 + a + 1 ≤ K - 1`.
-/

namespace OMA.EvenBSpider

open Finset SimpleGraph

/-- Spider edge relation with `a` legs of length 1, `b` of length 2, `c` of length 3. -/
private def E (a b c x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
  (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
  (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)

/-- 6-block apex-zero graceful labeling for `S(2^b, 3^c)` when `b + c` is odd. -/
private def L_odd (b c p : ℕ) : ℕ :=
  let s := (b + c) / 2
  let c1 := (c + 1) / 2
  let c2 := c / 2
  let b1 := s + 1 - c1
  let b2 := s - c2
  let m0 := 2 * b + 3 * c
  if p = 0 then 0
  else if p ≤ b then
    if p - 1 < b1 then m0 - (c1 + (p - 1)) else s - ((p - 1) - b1)
  else if p ≤ b + c then
    if p - b - 1 < c1 then m0 - (p - b - 1) else s - (b2 + ((p - b - 1) - c1))
  else if p ≤ 2 * b + c then
    if p - b - c - 1 < b1 then s + 1 + (c1 + (p - b - c - 1))
    else 2 * s + c + 2 + ((p - b - c - 1) - b1)
  else if p ≤ 2 * b + 2 * c then
    if p - 2 * b - c - 1 < c1 then s + 1 + (p - 2 * b - c - 1)
    else 2 * s + c + 2 + b2 + ((p - 2 * b - c - 1) - c1)
  else
    if p - 2 * b - 2 * c - 1 < c1 then 2 * s + c + 1 - (p - 2 * b - 2 * c - 1)
    else 2 * s + c2 + 1 - ((p - 2 * b - 2 * c - 1) - c1)

private lemma L_odd_zero (b c : ℕ) : L_odd b c 0 = 0 := by
  unfold L_odd; simp

private lemma L_odd_b_hi (b c p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ b)
    (h3 : p - 1 < (b + c) / 2 + 1 - (c + 1) / 2) :
    L_odd b c p = 2 * b + 3 * c - ((c + 1) / 2 + (p - 1)) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_pos h2, if_pos h3]

private lemma L_odd_b_lo (b c p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ b)
    (h3 : ¬ p - 1 < (b + c) / 2 + 1 - (c + 1) / 2) :
    L_odd b c p = (b + c) / 2 - ((p - 1) - ((b + c) / 2 + 1 - (c + 1) / 2)) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_pos h2, if_neg h3]

private lemma L_odd_c_hi (b c p : ℕ) (h1 : b < p) (h2 : p ≤ b + c)
    (h3 : p - b - 1 < (c + 1) / 2) :
    L_odd b c p = 2 * b + 3 * c - (p - b - 1) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos h2, if_pos h3]

private lemma L_odd_c_lo (b c p : ℕ) (h1 : b < p) (h2 : p ≤ b + c)
    (h3 : ¬ p - b - 1 < (c + 1) / 2) :
    L_odd b c p = (b + c) / 2 - (((b + c) / 2 - c / 2) + ((p - b - 1) - (c + 1) / 2)) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos h2, if_neg h3]

private lemma L_odd_b2_lo (b c p : ℕ) (h1 : b + c < p) (h2 : p ≤ 2 * b + c)
    (h3 : p - b - c - 1 < (b + c) / 2 + 1 - (c + 1) / 2) :
    L_odd b c p = (b + c) / 2 + 1 + ((c + 1) / 2 + (p - b - c - 1)) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_pos h3]

private lemma L_odd_b2_hi (b c p : ℕ) (h1 : b + c < p) (h2 : p ≤ 2 * b + c)
    (h3 : ¬ p - b - c - 1 < (b + c) / 2 + 1 - (c + 1) / 2) :
    L_odd b c p =
      2 * ((b + c) / 2) + c + 2 + ((p - b - c - 1) - ((b + c) / 2 + 1 - (c + 1) / 2)) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_neg h3]

private lemma L_odd_c2_lo (b c p : ℕ) (h1 : 2 * b + c < p) (h2 : p ≤ 2 * b + 2 * c)
    (h3 : p - 2 * b - c - 1 < (c + 1) / 2) :
    L_odd b c p = (b + c) / 2 + 1 + (p - 2 * b - c - 1) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos h2, if_pos h3]

private lemma L_odd_c2_hi (b c p : ℕ) (h1 : 2 * b + c < p) (h2 : p ≤ 2 * b + 2 * c)
    (h3 : ¬ p - 2 * b - c - 1 < (c + 1) / 2) :
    L_odd b c p =
      2 * ((b + c) / 2) + c + 2 + ((b + c) / 2 - c / 2) + ((p - 2 * b - c - 1) - (c + 1) / 2) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos h2, if_neg h3]

private lemma L_odd_c3_hi (b c p : ℕ) (h1 : 2 * b + 2 * c < p)
    (h3 : p - 2 * b - 2 * c - 1 < (c + 1) / 2) :
    L_odd b c p = 2 * ((b + c) / 2) + c + 1 - (p - 2 * b - 2 * c - 1) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos h3]

private lemma L_odd_c3_lo (b c p : ℕ) (h1 : 2 * b + 2 * c < p)
    (h3 : ¬ p - 2 * b - 2 * c - 1 < (c + 1) / 2) :
    L_odd b c p = 2 * ((b + c) / 2) + c / 2 + 1 - ((p - 2 * b - 2 * c - 1) - (c + 1) / 2) := by
  unfold L_odd; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg h3]

/-- Exact disjoint block characterization of `L_odd` on `[0, 2b + 3c]`. -/
private lemma L_odd_eq_cases (b c : ℕ) (hodd : (b + c) % 2 = 1) (p : ℕ)
    (hp : p ≤ 2 * b + 3 * c) :
    let s := (b + c) / 2
    let c1 := (c + 1) / 2
    let c2 := c / 2
    let b1 := s + 1 - c1
    let b2 := s - c2
    let m0 := 2 * b + 3 * c
    let v := L_odd b c p
    (p = 0 ∧ v = 0) ∨
    (1 ≤ v ∧ v ≤ s ∧
      ((b1 + 1 ≤ p ∧ p ≤ b ∧ v = s - (p - 1 - b1)) ∨
       (b + c1 + 1 ≤ p ∧ p ≤ b + c ∧ v = s - (b2 + (p - b - 1 - c1))))) ∨
    (s + 1 ≤ v ∧ v ≤ 2 * s + 1 ∧
      ((b + c + 1 ≤ p ∧ p ≤ b + c + b1 ∧ v = s + 1 + c1 + (p - b - c - 1)) ∨
       (2 * b + c + 1 ≤ p ∧ p ≤ 2 * b + c + c1 ∧ v = s + 1 + (p - 2 * b - c - 1)))) ∨
    (2 * s + 2 ≤ v ∧ v ≤ 2 * s + c2 + 1 ∧
      (2 * b + 2 * c + c1 + 1 ≤ p ∧ p ≤ 2 * b + 3 * c ∧
       v = 2 * s + c2 + 1 - (p - 2 * b - 2 * c - 1 - c1))) ∨
    (2 * s + c2 + 2 ≤ v ∧ v ≤ 2 * s + c + 1 ∧
      (2 * b + 2 * c + 1 ≤ p ∧ p ≤ 2 * b + 2 * c + c1 ∧
       v = 2 * s + c + 1 - (p - 2 * b - 2 * c - 1))) ∨
    (2 * s + c + 2 ≤ v ∧ v ≤ 3 * s + c + 1 ∧
      ((b + c + b1 + 1 ≤ p ∧ p ≤ 2 * b + c ∧ v = 2 * s + c + 2 + (p - b - c - 1 - b1)) ∨
       (2 * b + c + c1 + 1 ≤ p ∧ p ≤ 2 * b + 2 * c ∧
        v = 2 * s + c + 2 + b2 + (p - 2 * b - c - 1 - c1)))) ∨
    (3 * s + c + 2 ≤ v ∧ v ≤ 4 * s + c + 2 ∧
      ((1 ≤ p ∧ p ≤ b1 ∧ v = m0 - (c1 + (p - 1))) ∨
       (b + 1 ≤ p ∧ p ≤ b + c1 ∧ v = m0 - (p - b - 1)))) := by
  dsimp only
  by_cases h0 : p = 0
  · subst h0; left; exact ⟨rfl, L_odd_zero b c⟩
  by_cases hb : p ≤ b
  · by_cases ht : p - 1 < (b + c) / 2 + 1 - (c + 1) / 2
    · rw [L_odd_b_hi b c p (by omega) hb ht]
      right; right; right; right; right; right; refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, rfl⟩⟩
    · rw [L_odd_b_lo b c p (by omega) hb ht]
      right; left; refine ⟨by omega, by omega, Or.inl ⟨by omega, hb, rfl⟩⟩
  by_cases hc : p ≤ b + c
  · by_cases hu : p - b - 1 < (c + 1) / 2
    · rw [L_odd_c_hi b c p (by omega) hc hu]
      right; right; right; right; right; right; refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, rfl⟩⟩
    · rw [L_odd_c_lo b c p (by omega) hc hu]
      right; left; refine ⟨by omega, by omega, Or.inr ⟨by omega, hc, rfl⟩⟩
  by_cases hb2 : p ≤ 2 * b + c
  · by_cases ht : p - b - c - 1 < (b + c) / 2 + 1 - (c + 1) / 2
    · rw [L_odd_b2_lo b c p (by omega) hb2 ht]
      right; right; left; refine ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · rw [L_odd_b2_hi b c p (by omega) hb2 ht]
      right; right; right; right; right; left; refine ⟨by omega, by omega, Or.inl ⟨by omega, hb2, rfl⟩⟩
  by_cases hc2 : p ≤ 2 * b + 2 * c
  · by_cases hu : p - 2 * b - c - 1 < (c + 1) / 2
    · rw [L_odd_c2_lo b c p (by omega) hc2 hu]
      right; right; left; refine ⟨by omega, by omega, Or.inr ⟨by omega, by omega, rfl⟩⟩
    · rw [L_odd_c2_hi b c p (by omega) hc2 hu]
      right; right; right; right; right; left; refine ⟨by omega, by omega, Or.inr ⟨by omega, hc2, rfl⟩⟩
  by_cases hu : p - 2 * b - 2 * c - 1 < (c + 1) / 2
  · rw [L_odd_c3_hi b c p (by omega) hu]
    right; right; right; right; left; exact ⟨by omega, by omega, by omega, by omega, rfl⟩
  · rw [L_odd_c3_lo b c p (by omega) hu]
    right; right; right; left; exact ⟨by omega, by omega, by omega, hp, rfl⟩

private lemma L_odd_le (b c : ℕ) (hodd : (b + c) % 2 = 1) (p : ℕ) (hp : p ≤ 2 * b + 3 * c) :
    L_odd b c p ≤ 2 * b + 3 * c := by
  have h := L_odd_eq_cases b c hodd p hp
  dsimp only at h
  rcases h with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma L_odd_inj (b c : ℕ) (hodd : (b + c) % 2 = 1) {p q : ℕ}
    (hp : p ≤ 2 * b + 3 * c) (hq : q ≤ 2 * b + 3 * c)
    (heq : L_odd b c p = L_odd b c q) : p = q := by
  have hp' := L_odd_eq_cases b c hodd p hp
  have hq' := L_odd_eq_cases b c hodd q hq
  dsimp only at hp' hq'
  rw [heq] at hp'
  rcases hp' with ⟨hp0, hv⟩ | ⟨hv1, hv2, hp1⟩ | ⟨hv1, hv2, hp1⟩ |
      ⟨hv1, hv2, hp1⟩ | ⟨hv1, hv2, hp1⟩ | ⟨hv1, hv2, hp1⟩ | ⟨hv1, hv2, hp1⟩
  · rcases hq' with ⟨hq0, _⟩ | _ | _ | _ | _ | _ | _ <;> omega
  · rcases hq' with ⟨_, _⟩ | ⟨_, _, hq1⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    all_goals try omega
  · rcases hq' with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hq1⟩ | ⟨_, _, _⟩ |
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    all_goals try omega
  · rcases hq' with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hq1⟩ |
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · rcases hq' with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
        ⟨_, _, hq1⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · rcases hq' with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
        ⟨_, _, _⟩ | ⟨_, _, hq1⟩ | ⟨_, _, _⟩
    all_goals try omega
  · rcases hq' with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
        ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hq1⟩
    all_goals try omega

private lemma L_odd_diff (b c : ℕ) (hodd : (b + c) % 2 = 1) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * b + 3 * c) :
    ∃ x y, x ≤ 2 * b + 3 * c ∧ y ≤ 2 * b + 3 * c ∧ E 0 b c x y ∧
      Nat.dist (L_odd b c x) (L_odd b c y) = d := by
  set s := (b + c) / 2
  set c1 := (c + 1) / 2
  set c2 := c / 2
  set b1 := s + 1 - c1
  set b2 := s - c2
  set m0 := 2 * b + 3 * c
  have hpart : d ≤ s ∨ (s + 1 ≤ d ∧ d ≤ s + c) ∨
      (s + c + 1 ≤ d ∧ d ≤ 3 * s + c + 1) ∨ 3 * s + c + 2 ≤ d := by omega
  rcases hpart with hds | ⟨hds1, hds2⟩ | ⟨hds1, hds2⟩ | hds
  · -- Range 1: [1, s] from Group 2 edges (0, X2)
    set i := s - d
    by_cases hi : i < b2
    · refine ⟨0, 1 + b1 + i, by omega, by omega,
        Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      rw [L_odd_zero, L_odd_b_lo b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
    · refine ⟨0, b + 1 + c1 + (i - b2), by omega, by omega,
        Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      rw [L_odd_zero, L_odd_c_lo b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
  · -- Range 2: [s + 1, s + c] from Z1 - Y1 and Y2 - Z2
    by_cases hp : (s + c - d) % 2 = 0
    · set u := (s + c - d) / 2
      refine ⟨2 * b + c + 1 + u, 2 * b + 2 * c + 1 + u, by omega, by omega,
        Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), ?_⟩
      rw [L_odd_c2_lo b c _ (by omega) (by omega) (by omega),
          L_odd_c3_hi b c _ (by omega) (by omega), Nat.dist]; omega
    · set j := (d - (s + c1 - c2 + 1)) / 2
      refine ⟨2 * b + c + 1 + c1 + j, 2 * b + 2 * c + 1 + c1 + j, by omega, by omega,
        Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), ?_⟩
      rw [L_odd_c2_hi b c _ (by omega) (by omega) (by omega),
          L_odd_c3_lo b c _ (by omega) (by omega), Nat.dist]; omega
  · -- Range 3: [s + c + 1, 3 * s + c + 1] from X1 - Y1 and Y2 - X2
    by_cases hp : (3 * s + c + 1 - d) % 2 = 0
    · set i := (3 * s + c + 1 - d) / 2
      by_cases hi : i < c1
      · refine ⟨b + 1 + i, 2 * b + c + 1 + i, by omega, by omega,
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
        rw [L_odd_c_hi b c _ (by omega) (by omega) (by omega),
            L_odd_c2_lo b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
      · refine ⟨1 + (i - c1), b + c + 1 + (i - c1), by omega, by omega,
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
        rw [L_odd_b_hi b c _ (by omega) (by omega) (by omega),
            L_odd_b2_lo b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
    · set i := (d - (s + c + 2)) / 2
      by_cases hi : i < b2
      · refine ⟨1 + b1 + i, b + c + 1 + b1 + i, by omega, by omega,
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
        rw [L_odd_b_lo b c _ (by omega) (by omega) (by omega),
            L_odd_b2_hi b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
      · refine ⟨b + 1 + c1 + (i - b2), 2 * b + c + 1 + c1 + (i - b2), by omega, by omega,
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
        rw [L_odd_c_lo b c _ (by omega) (by omega) (by omega),
            L_odd_c2_hi b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
  · -- Range 4: [3 * s + c + 2, 4 * s + c + 2] from Group 1 edges (0, X1)
    set i := m0 - d
    by_cases hi : i < c1
    · refine ⟨0, b + 1 + i, by omega, by omega,
        Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      rw [L_odd_zero, L_odd_c_hi b c _ (by omega) (by omega) (by omega), Nat.dist]; omega
    · refine ⟨0, 1 + (i - c1), by omega, by omega,
        Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      rw [L_odd_zero, L_odd_b_hi b c _ (by omega) (by omega) (by omega), Nat.dist]; omega

/-- Embedding of `S(2^(b-1), 3^c)` into `S(2^b, 3^c)` skipping the last 2-leg `(b, 2b+c)`. -/
private def mapFwd (b c q : ℕ) : ℕ :=
  if q = 0 then 0
  else if q < b then q
  else if q < b + c then q + 1
  else if q < 2 * b + c - 1 then q + 1
  else q + 2

private def mapBack (a b c p : ℕ) : ℕ :=
  let q := p - a
  if q < b then q
  else if q ≤ b + c then q - 1
  else if q < 2 * b + c then q - 1
  else q - 2

private def L_full (a b c p : ℕ) : ℕ :=
  let m0 := 2 * b + 3 * c
  if c % 2 = 1 then
    if p = 0 then 0
    else if p ≤ a then m0 + p
    else L_odd b c (p - a)
  else
    if p = 0 then 1
    else if p ≤ a then m0 + 1 + p
    else if p = a + b then m0
    else if p = a + 2 * b + c then 0
    else L_odd (b - 1) c (mapBack a b c p) + 1

private lemma L_full_le (a b c : ℕ) (hb_ev : Even b) (hb_pos : 0 < b)
    (p : ℕ) (hp : p ≤ a + 2 * b + 3 * c) :
    L_full a b c p ≤ a + 2 * b + 3 * c + 1 := by
  unfold L_full
  by_cases hc : c % 2 = 1
  · simp only [hc, if_true]
    have hodd : (b + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
    split_ifs
    · omega
    · omega
    · have := L_odd_le b c hodd (p - a) (by omega); omega
  · simp only [hc, if_false]
    have hodd : ((b - 1) + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
    split_ifs
    · omega
    · omega
    · omega
    · omega
    · have hmb : mapBack a b c p ≤ 2 * (b - 1) + 3 * c := by
        unfold mapBack; dsimp only; split_ifs <;> omega
      have := L_odd_le (b - 1) c hodd (mapBack a b c p) hmb
      omega

private lemma mapBack_inj (a b c : ℕ) (hb_pos : 0 < b) {p q : ℕ}
    (hp1 : a < p) (hp2 : p ≤ a + 2 * b + 3 * c)
    (hp3 : p ≠ a + b) (hp4 : p ≠ a + 2 * b + c)
    (hq1 : a < q) (hq2 : q ≤ a + 2 * b + 3 * c)
    (hq3 : q ≠ a + b) (hq4 : q ≠ a + 2 * b + c)
    (heq : mapBack a b c p = mapBack a b c q) : p = q := by
  unfold mapBack at heq; dsimp only at heq
  split_ifs at heq <;> omega

private lemma L_full_odd_spec (a b c : ℕ) (hb_ev : Even b) (hc : c % 2 = 1)
    (r : ℕ) (hr : r ≤ a + 2 * b + 3 * c) :
    (r = 0 ∧ L_full a b c r = 0) ∨
    (1 ≤ r ∧ r ≤ a ∧ L_full a b c r = 2 * b + 3 * c + r) ∨
    (a < r ∧ 1 ≤ L_full a b c r ∧ L_full a b c r ≤ 2 * b + 3 * c ∧
      L_full a b c r = L_odd b c (r - a)) := by
  have hodd : (b + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
  unfold L_full; simp only [hc, if_true]
  by_cases hr0 : r = 0
  · left; exact ⟨hr0, by rw [if_pos hr0]⟩
  · by_cases hra : r ≤ a
    · right; left; exact ⟨by omega, hra, by rw [if_neg hr0, if_pos hra]⟩
    · right; right
      rw [if_neg hr0, if_neg hra]
      refine ⟨by omega, ?_, L_odd_le b c hodd (r - a) (by omega), rfl⟩
      by_contra hlt
      have hz : L_odd b c (r - a) = 0 := by omega
      have h0 := L_odd_inj b c hodd (by omega) (by omega) (hz.trans (L_odd_zero b c).symm)
      omega

private lemma L_full_even_spec (a b c : ℕ) (hb_ev : Even b) (hb_pos : 0 < b) (hc : c % 2 ≠ 1)
    (r : ℕ) (hr : r ≤ a + 2 * b + 3 * c) :
    (r = 0 ∧ L_full a b c r = 1) ∨
    (1 ≤ r ∧ r ≤ a ∧ L_full a b c r = 2 * b + 3 * c + 1 + r) ∨
    (r = a + b ∧ L_full a b c r = 2 * b + 3 * c) ∨
    (r = a + 2 * b + c ∧ L_full a b c r = 0) ∨
    (a < r ∧ r ≠ a + b ∧ r ≠ a + 2 * b + c ∧
      2 ≤ L_full a b c r ∧ L_full a b c r ≤ 2 * b + 3 * c - 1 ∧
      L_full a b c r = L_odd (b - 1) c (mapBack a b c r) + 1) := by
  have hodd : ((b - 1) + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
  unfold L_full; simp only [hc, if_false]
  by_cases hr0 : r = 0
  · left; exact ⟨hr0, by rw [if_pos hr0]⟩
  · by_cases hra : r ≤ a
    · right; left; exact ⟨by omega, hra, by rw [if_neg hr0, if_pos hra]⟩
    · by_cases hrb : r = a + b
      · right; right; left; exact ⟨hrb, by rw [if_neg hr0, if_neg hra, if_pos hrb]⟩
      · by_cases hr2b : r = a + 2 * b + c
        · right; right; right; left
          exact ⟨hr2b, by rw [if_neg hr0, if_neg hra, if_neg hrb, if_pos hr2b]⟩
        · right; right; right; right
          rw [if_neg hr0, if_neg hra, if_neg hrb, if_neg hr2b]
          have hmb : mapBack a b c r ≤ 2 * (b - 1) + 3 * c := by
            unfold mapBack; dsimp only; split_ifs <;> omega
          have hle := L_odd_le (b - 1) c hodd (mapBack a b c r) hmb
          refine ⟨by omega, hrb, hr2b, ?_, by omega, rfl⟩
          by_contra hlt
          have hz : L_odd (b - 1) c (mapBack a b c r) = 0 := by omega
          have hmb0 :=
            L_odd_inj (b - 1) c hodd hmb (by omega) (hz.trans (L_odd_zero (b - 1) c).symm)
          unfold mapBack at hmb0; dsimp only at hmb0; split_ifs at hmb0 <;> omega

private lemma L_full_inj (a b c : ℕ) (hb_ev : Even b) (hb_pos : 0 < b)
    {p q : ℕ} (hp : p ≤ a + 2 * b + 3 * c) (hq : q ≤ a + 2 * b + 3 * c)
    (heq : L_full a b c p = L_full a b c q) : p = q := by
  by_cases hc : c % 2 = 1
  · have hodd : (b + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
    have sp := L_full_odd_spec a b c hb_ev hc p hp
    have sq := L_full_odd_spec a b c hb_ev hc q hq
    rcases sp with ⟨hp0, hv1⟩ | ⟨hp1, hp2, hv1⟩ | ⟨hp1, hv1, hv2, hvp⟩ <;>
    rcases sq with ⟨hq0, hv3⟩ | ⟨hq1, hq2, hv3⟩ | ⟨hq1, hv3, hv4, hvq⟩
    all_goals try omega
    have : p - a = q - a :=
      L_odd_inj b c hodd (by omega) (by omega) (by omega)
    omega
  · have hodd : ((b - 1) + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
    have sp := L_full_even_spec a b c hb_ev hb_pos hc p hp
    have sq := L_full_even_spec a b c hb_ev hb_pos hc q hq
    rcases sp with ⟨hp0, hv1⟩ | ⟨hp1, hp2, hv1⟩ | ⟨hp0, hv1⟩ | ⟨hp0, hv1⟩ |
        ⟨hp1, hp2, hp3, hv1, hv2, hvp⟩ <;>
    rcases sq with ⟨hq0, hv3⟩ | ⟨hq1, hq2, hv3⟩ | ⟨hq0, hv3⟩ | ⟨hq0, hv3⟩ |
        ⟨hq1, hq2, hq3, hv3, hv4, hvq⟩
    all_goals try omega
    have hmbp : mapBack a b c p ≤ 2 * (b - 1) + 3 * c := by
      unfold mapBack; dsimp only; split_ifs <;> omega
    have hmbq : mapBack a b c q ≤ 2 * (b - 1) + 3 * c := by
      unfold mapBack; dsimp only; split_ifs <;> omega
    have hinv : mapBack a b c p = mapBack a b c q :=
      L_odd_inj (b - 1) c hodd hmbp hmbq (by omega)
    exact mapBack_inj a b c hb_pos hp1 hp hp2 hp3 hq1 hq hq2 hq3 hinv

private lemma L_full_diff (a b c : ℕ) (hb_ev : Even b) (hb_pos : 0 < b)
    (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ a + 2 * b + 3 * c) :
    ∃ x y, x ≤ a + 2 * b + 3 * c ∧ y ≤ a + 2 * b + 3 * c ∧ E a b c x y ∧
      Nat.dist (L_full a b c x) (L_full a b c y) = d := by
  set m0 := 2 * b + 3 * c
  by_cases hc : c % 2 = 1
  · have hodd : (b + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
    by_cases hdm : d ≤ m0
    · obtain ⟨x', y', hx', hy', hE', hd'⟩ := L_odd_diff b c hodd d hd1 hdm
      rcases hE' with ⟨rfl, hy1, hy2⟩ | ⟨hx1, hx2, hy_eq⟩ | ⟨hx1, hx2, hy_eq⟩
      · refine ⟨0, a + y', by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
        have hL0 : L_full a b c 0 = 0 := by unfold L_full; simp [hc]
        have hLy : L_full a b c (a + y') = L_odd b c y' := by
          unfold L_full; simp only [hc, if_true]; split_ifs <;> try omega
          congr 1; omega
        rw [hL0, hLy, ← L_odd_zero b c]; exact hd'
      · refine ⟨a + x', a + y', by omega, by omega,
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
        have hLx : L_full a b c (a + x') = L_odd b c x' := by
          unfold L_full; simp only [hc, if_true]; split_ifs <;> try omega
          congr 1; omega
        have hLy : L_full a b c (a + y') = L_odd b c y' := by
          unfold L_full; simp only [hc, if_true]; split_ifs <;> try omega
          congr 1; omega
        rw [hLx, hLy]; exact hd'
      · refine ⟨a + x', a + y', by omega, by omega,
          Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), ?_⟩
        have hLx : L_full a b c (a + x') = L_odd b c x' := by
          unfold L_full; simp only [hc, if_true]; split_ifs <;> try omega
          congr 1; omega
        have hLy : L_full a b c (a + y') = L_odd b c y' := by
          unfold L_full; simp only [hc, if_true]; split_ifs <;> try omega
          congr 1; omega
        rw [hLx, hLy]; exact hd'
    · refine ⟨0, d - m0, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
      unfold L_full; simp only [hc, if_true]; rw [Nat.dist]; split_ifs <;> omega
  · have hodd : ((b - 1) + c) % 2 = 1 := by obtain ⟨k, hk⟩ := hb_ev; omega
    by_cases hdm : d ≤ m0 - 2
    · obtain ⟨x', y', hx', hy', hE', hd'⟩ := L_odd_diff (b - 1) c hodd d hd1 (by omega)
      have hmb_fwd : ∀ q, q ≤ 2 * (b - 1) + 3 * c →
          mapBack a b c (a + mapFwd b c q) = q := by
        intro q hq; unfold mapBack mapFwd; dsimp only; split_ifs <;> omega
      have hL_fwd : ∀ q, 1 ≤ q → q ≤ 2 * (b - 1) + 3 * c →
          L_full a b c (a + mapFwd b c q) = L_odd (b - 1) c q + 1 := by
        intro q hq1 hq2
        have hm := hmb_fwd q hq2
        have hne1 : a + mapFwd b c q ≠ 0 := by unfold mapFwd; split_ifs <;> omega
        have hne2 : ¬ (a + mapFwd b c q ≤ a) := by unfold mapFwd; split_ifs <;> omega
        have hne3 : a + mapFwd b c q ≠ a + b := by unfold mapFwd; split_ifs <;> omega
        have hne4 : a + mapFwd b c q ≠ a + 2 * b + c := by unfold mapFwd; split_ifs <;> omega
        unfold L_full
        simp only [hc, if_false, hne1, hne2, hne3, hne4, if_false]
        rw [hm]
      have hdist_succ : ∀ u v, Nat.dist (u + 1) (v + 1) = Nat.dist u v := by
        intro u v; simp only [Nat.dist]; omega
      rcases hE' with ⟨rfl, hy1, hy2⟩ | ⟨hx1, hx2, hy_eq⟩ | ⟨hx1, hx2, hy_eq⟩
      · refine ⟨0, a + mapFwd b c y', by omega, ?_, Or.inl ⟨rfl, ?_, ?_⟩, ?_⟩
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · have hL0 : L_full a b c 0 = 1 := by unfold L_full; simp [hc]
          have hLy := hL_fwd y' hy1 hy'
          rw [L_odd_zero] at hd'
          rw [hL0, hLy, Nat.dist]
          rw [Nat.dist] at hd'
          omega
      · refine ⟨a + mapFwd b c x', a + mapFwd b c y', ?_, ?_,
          Or.inr (Or.inl ⟨?_, ?_, ?_⟩), ?_⟩
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · rw [hL_fwd x' (by omega) hx', hL_fwd y' (by omega) hy', hdist_succ]; exact hd'
      · refine ⟨a + mapFwd b c x', a + mapFwd b c y', ?_, ?_,
          Or.inr (Or.inr ⟨?_, ?_, ?_⟩), ?_⟩
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · unfold mapFwd; split_ifs <;> omega
        · rw [hL_fwd x' (by omega) hx', hL_fwd y' (by omega) hy', hdist_succ]; exact hd'
    · by_cases hdm1 : d = m0 - 1
      · refine ⟨0, a + b, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
        unfold L_full; simp only [hc, if_false]; rw [Nat.dist]; split_ifs <;> omega
      · by_cases hdm2 : d = m0
        · refine ⟨a + b, a + 2 * b + c, by omega, by omega,
            Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_⟩
          unfold L_full; simp only [hc, if_false]; rw [Nat.dist]; split_ifs <;> omega
        · refine ⟨0, d - m0, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩, ?_⟩
          unfold L_full; simp only [hc, if_false]; rw [Nat.dist]; split_ifs <;> omega

end OMA.EvenBSpider

theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro V _ _ T _ K tree hsp _ _ _ _ hK1 _ _ _ _
  obtain ⟨a, b, c, φ, ⟨hb_ev, hb_pos⟩, hφ_inj, hφ_le, hφ_surj, hAdj⟩ := hsp
  have hcardV : Fintype.card V = a + 2 * b + 3 * c + 1 := by
    have hbij : Function.Bijective (fun v : V => (⟨φ v, Nat.lt_succ_of_le (hφ_le v)⟩ :
        Fin (a + 2 * b + 3 * c + 1))) := by
      refine ⟨fun u v h => hφ_inj (congrArg Fin.val h), fun ⟨p, hp⟩ => ?_⟩
      obtain ⟨v, hv⟩ := hφ_surj p (Nat.lt_succ_iff.mp hp)
      exact ⟨v, Fin.ext hv⟩
    simpa [Fintype.card_fin] using Fintype.card_of_bijective hbij
  have hcardE : T.edgeFinset.card = a + 2 * b + 3 * c := by
    have := tree.card_edgeFinset
    omega
  refine ⟨fun v => OMA.EvenBSpider.L_full a b c (φ v), ?_, ?_, ?_⟩
  · intro u v h
    exact hφ_inj (OMA.EvenBSpider.L_full_inj a b c hb_ev hb_pos (hφ_le u) (hφ_le v) h)
  · intro v
    dsimp only
    have := OMA.EvenBSpider.L_full_le a b c hb_ev hb_pos (φ v) (hφ_le v)
    omega
  · intro d hd
    rw [Finset.mem_Icc, hcardE] at hd
    obtain ⟨x, y, hx, hy, hE, hdist⟩ :=
      OMA.EvenBSpider.L_full_diff a b c hb_ev hb_pos d hd.1 hd.2
    obtain ⟨u, hu⟩ := hφ_surj x hx
    obtain ⟨v, hv⟩ := hφ_surj y hy
    refine ⟨u, v, ?_, ?_⟩
    · rw [hAdj, hu, hv]; exact Or.inl hE
    · dsimp only; rw [hu, hv]; exact hdist
