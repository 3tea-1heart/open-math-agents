import OMAStatements.S_mo_338650_c2

namespace OMA.P_mo_338650_c2

open OMA.S_mo_338650_c2

lemma W.cast {b k k' : ℕ} {x x' : ℚ} (h : Writable b k x) (hk : k = k') (hx : x = x') :
    Writable b k' x' := by subst hk; subst hx; exact h

/-! ### Lower bound, `b = m + 1` with `m ≥ 2` -/

lemma box {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {x : ℚ} (h : Writable (m + 1) k x) :
    ∃ p q : ℤ, q ≠ 0 ∧ x = p / q ∧ |p| ≤ (m : ℤ) ^ k ∧ (m : ℤ) * |q| ≤ (m : ℤ) ^ k := by
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have key : ∀ {j k : ℕ} {a b c d : ℤ}, |a| ≤ (m : ℤ) ^ j → (m : ℤ) * |b| ≤ (m : ℤ) ^ j →
      |c| ≤ (m : ℤ) ^ k → (m : ℤ) * |d| ≤ (m : ℤ) ^ k →
      |a| * |d| + |b| * |c| ≤ (m : ℤ) ^ (j + k) ∧ (m : ℤ) * (|b| * |d|) ≤ (m : ℤ) ^ (j + k) ∧
      |a| * |c| ≤ (m : ℤ) ^ (j + k) ∧ (m : ℤ) * (|a| * |d|) ≤ (m : ℤ) ^ (j + k) ∧
      (m : ℤ) * (|b| * |c|) ≤ (m : ℤ) ^ (j + k) := by
    intro j k a b c d ha hb hc hd
    rw [pow_add]
    generalize (m : ℤ) ^ j = A at *
    generalize (m : ℤ) ^ k = B at *
    have a0 := abs_nonneg a
    have b0 := abs_nonneg b
    have c0 := abs_nonneg c
    have d0 := abs_nonneg d
    generalize |a| = a at *
    generalize |b| = b at *
    generalize |c| = c at *
    generalize |d| = d at *
    have A0 : 0 ≤ A := a0.trans ha
    have B0 : 0 ≤ B := c0.trans hc
    have e1 : a * (m * d) ≤ A * B := mul_le_mul ha hd (by positivity) A0
    have e2 : (m * b) * c ≤ A * B := mul_le_mul hb hc c0 A0
    have e3 : a * c ≤ A * B := mul_le_mul ha hc c0 A0
    have e4 : (m * b) * (m * d) ≤ A * B := mul_le_mul hb hd (by positivity) A0
    have ad := mul_nonneg a0 d0
    have bc := mul_nonneg b0 c0
    have bd := mul_nonneg b0 d0
    refine ⟨?_, ?_, e3, by linarith, by linarith⟩
    · nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m) bd]
  induction h with
  | digit d h1 h2 =>
    refine ⟨d, 1, one_ne_zero, by simp, ?_, by simp⟩
    rw [Nat.abs_cast, pow_one]; exact_mod_cast Nat.lt_succ_iff.mp h2
  | add _ _ ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1, h2⟩ := ih1
    obtain ⟨c, d, hd, rfl, h3, h4⟩ := ih2
    obtain ⟨k1, k2, -⟩ := key h1 h2 h3 h4
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨a * d + b * c, b * d, mul_ne_zero hb hd, by push_cast; field_simp, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rwa [abs_mul, abs_mul]
    · rwa [abs_mul]
  | sub _ _ ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1, h2⟩ := ih1
    obtain ⟨c, d, hd, rfl, h3, h4⟩ := ih2
    obtain ⟨k1, k2, -⟩ := key h1 h2 h3 h4
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨a * d - b * c, b * d, mul_ne_zero hb hd, by push_cast; field_simp, ?_, ?_⟩
    · refine (abs_sub _ _).trans ?_
      rwa [abs_mul, abs_mul]
    · rwa [abs_mul]
  | mul _ _ ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1, h2⟩ := ih1
    obtain ⟨c, d, hd, rfl, h3, h4⟩ := ih2
    obtain ⟨-, k2, k3, -⟩ := key h1 h2 h3 h4
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨a * c, b * d, mul_ne_zero hb hd, by push_cast; field_simp, ?_, ?_⟩
    · rwa [abs_mul]
    · rwa [abs_mul]
  | div _ _ hy ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1, h2⟩ := ih1
    obtain ⟨c, d, hd, rfl, h3, h4⟩ := ih2
    obtain ⟨-, -, -, k4, k5⟩ := key h1 h2 h3 h4
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hc : c ≠ 0 := by rintro rfl; simp at hy
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    refine ⟨a * d, b * c, mul_ne_zero hb hc, by push_cast; field_simp, ?_, ?_⟩
    · rw [abs_mul]
      nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg d)]
    · rwa [abs_mul]

lemma nat_le_abs {n : ℕ} {p q : ℤ} (hq : q ≠ 0) (h : (n : ℚ) = p / q) : (n : ℤ) ≤ |p| := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  rw [eq_div_iff hq'] at h
  have h' : (n : ℤ) * q = p := by exact_mod_cast h
  rw [← h', abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq)

lemma low_ge3 {m : ℕ} (hm : 2 ≤ m) {k n : ℕ} (h : Writable (m + 1) k (n : ℚ)) : n ≤ m ^ k := by
  obtain ⟨p, q, hq, hx, hp, -⟩ := box hm h
  exact_mod_cast (nat_le_abs hq hx).trans hp

/-! ### Lower bound, `b = 2` -/

/-- Membership in the down-closed hull of `(1, 1/3)`, `(2s, s)`, `(t, t)`, by support function. -/
def P (t s x y : ℝ) : Prop := ∀ F G H : ℝ, 0 ≤ F → 0 ≤ G → F + G / 3 ≤ H →
  F * (2 * s) + G * s ≤ H → F * t + G * t ≤ H → F * x + G * y ≤ H

lemma P.mono {t s x x' y : ℝ} (h : P t s x y) (hx : x' ≤ x) : P t s x' y := by
  intro F G H hF hG h1 h2 h3
  have := h F G H hF hG h1 h2 h3
  nlinarith [mul_le_mul_of_nonneg_left hx hF]

structure TS (t s : ℝ) : Prop where
  tt : t * t = s
  ts : t * s = 1 / 3
  ss : s * s = t / 3
  t1 : 0.693 ≤ t
  t2 : t ≤ 0.6934
  s1 : 0.48 ≤ s
  s2 : s ≤ 0.481

lemma exTS : ∃ t s : ℝ, TS t s := by
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 3 = 1 / 3 :=
    ⟨(1 / 3 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  have t1 : 0.693 ≤ t := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.mp h) t0 (n := 3) (by norm_num)
    norm_num [ht] at this
  have t2 : t ≤ 0.6934 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.mp h) (by norm_num) (n := 3) (by norm_num)
    norm_num [ht] at this
  refine ⟨t, t * t, rfl, by linarith [ht, (by ring : t * (t * t) = t ^ 3)], ?_, t1, t2, ?_, ?_⟩
  · linear_combination t * ht
  · nlinarith
  · nlinarith

section closure
variable {t s a b c d : ℝ}

/-- products of a coefficient with the vertex coordinates -/
lemma TS.facts (h : TS t s) {F : ℝ} (hF : 0 ≤ F) :
    F * (t * t) = F * s ∧ F * (t * s) = F / 3 ∧ F * (s * s) = F * t / 3 ∧
    F * 0.693 ≤ F * t ∧ F * t ≤ F * 0.6934 ∧ F * 0.48 ≤ F * s ∧ F * s ≤ F * 0.481 := by
  refine ⟨by rw [h.tt], by rw [h.ts]; ring, by rw [h.ss]; ring, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left h.t1 hF
  · exact mul_le_mul_of_nonneg_left h.t2 hF
  · exact mul_le_mul_of_nonneg_left h.s1 hF
  · exact mul_le_mul_of_nonneg_left h.s2 hF

lemma P.mul (h : TS t s) (h1 : P t s a b) (h2 : P t s c d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    P t s (a * c) (b * d) := by
  intro F G H hF hG e1 e2 e3
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.facts hF
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h.facts hG
  have ht : 0 ≤ t := by linarith [h.t1]
  have hs : 0 ≤ s := by linarith [h.s1]
  have := h1 (F * c) (G * d) H (by positivity) (by positivity)
    (by
      have := h2 F (G / 3) H hF (by positivity) (by linarith) (by linarith) (by linarith)
      linarith)
    (by
      have := h2 (F * (2 * s)) (G * s) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
    (by
      have := h2 (F * t) (G * t) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
  linarith

lemma P.div (h : TS t s) (h1 : P t s a b) (h2 : P t s c d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    P t s (a * d) (b * c) := by
  intro F G H hF hG e1 e2 e3
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.facts hF
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h.facts hG
  have ht : 0 ≤ t := by linarith [h.t1]
  have hs : 0 ≤ s := by linarith [h.s1]
  have := h1 (F * d) (G * c) H (by positivity) (by positivity)
    (by
      have := h2 (G / 3) F H (by positivity) hF (by linarith) (by linarith) (by linarith)
      linarith)
    (by
      have := h2 (G * s) (F * (2 * s)) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
    (by
      have := h2 (G * t) (F * t) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
  linarith

lemma P.add (h : TS t s) (h1 : P t s a b) (h2 : P t s c d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    P t s (a * d + b * c) (b * d) := by
  intro F G H hF hG e1 e2 e3
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.facts hF
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h.facts hG
  have ht : 0 ≤ t := by linarith [h.t1]
  have hs : 0 ≤ s := by linarith [h.s1]
  have := h1 (F * d) (F * c + G * d) H (by positivity) (by positivity)
    (by
      have := h2 (F / 3) (F + G / 3) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
    (by
      have := h2 (F * s) (F * (2 * s) + G * s) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
    (by
      have := h2 (F * t) (F * t + G * t) H (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith)
      linarith)
  linarith

end closure

lemma inv2 {t s : ℝ} (h : TS t s) {k : ℕ} {x : ℚ} (hw : Writable 2 k x) :
    ∃ p q : ℤ, q ≠ 0 ∧ x = p / q ∧ P t s (|(p : ℝ)| * t ^ k) (|(q : ℝ)| * t ^ k) := by
  have ht : 0 ≤ t := by linarith [h.t1]
  induction hw with
  | digit d h1 h2 =>
    obtain rfl : d = 1 := by omega
    refine ⟨1, 1, one_ne_zero, by simp, ?_⟩
    intro F G H _ _ _ _ e3
    simpa using e3
  | @add j k _ _ _ _ ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1⟩ := ih1
    obtain ⟨c, d, hd, rfl, h2⟩ := ih2
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨a * d + b * c, b * d, mul_ne_zero hb hd, by push_cast; field_simp, ?_⟩
    have := h1.add h h2 (by positivity) (by positivity)
    have e : |((b * d : ℤ) : ℝ)| * t ^ (j + k) = |(b : ℝ)| * t ^ j * (|(d : ℝ)| * t ^ k) := by
      push_cast; rw [abs_mul, pow_add]; ring
    rw [e]
    refine this.mono ?_
    have := abs_add_le ((a : ℝ) * d) (b * c)
    rw [abs_mul, abs_mul] at this
    push_cast
    rw [pow_add]
    calc _ ≤ (|(a : ℝ)| * |(d : ℝ)| + |(b : ℝ)| * |(c : ℝ)|) * (t ^ j * t ^ k) := by gcongr
      _ = _ := by ring
  | @sub j k _ _ _ _ ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1⟩ := ih1
    obtain ⟨c, d, hd, rfl, h2⟩ := ih2
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨a * d - b * c, b * d, mul_ne_zero hb hd, by push_cast; field_simp, ?_⟩
    have := h1.add h h2 (by positivity) (by positivity)
    have e : |((b * d : ℤ) : ℝ)| * t ^ (j + k) = |(b : ℝ)| * t ^ j * (|(d : ℝ)| * t ^ k) := by
      push_cast; rw [abs_mul, pow_add]; ring
    rw [e]
    refine this.mono ?_
    have := abs_sub ((a : ℝ) * d) (b * c)
    rw [abs_mul, abs_mul] at this
    push_cast
    rw [pow_add]
    calc _ ≤ (|(a : ℝ)| * |(d : ℝ)| + |(b : ℝ)| * |(c : ℝ)|) * (t ^ j * t ^ k) := by gcongr
      _ = _ := by ring
  | @mul j k _ _ _ _ ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1⟩ := ih1
    obtain ⟨c, d, hd, rfl, h2⟩ := ih2
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨a * c, b * d, mul_ne_zero hb hd, by push_cast; field_simp, ?_⟩
    have := h1.mul h h2 (by positivity) (by positivity)
    convert this using 1 <;> (push_cast; rw [abs_mul, pow_add]; ring)
  | @div j k _ _ _ _ hy ih1 ih2 =>
    obtain ⟨a, b, hb, rfl, h1⟩ := ih1
    obtain ⟨c, d, hd, rfl, h2⟩ := ih2
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hc : c ≠ 0 := by rintro rfl; simp at hy
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    refine ⟨a * d, b * c, mul_ne_zero hb hc, by push_cast; field_simp, ?_⟩
    have := h1.div h h2 (by positivity) (by positivity)
    convert this using 1 <;> (push_cast; rw [abs_mul, pow_add]; ring)

lemma low_2 {k n : ℕ} (hw : Writable 2 k (n : ℚ)) : n ^ 3 ≤ 3 ^ k := by
  obtain ⟨t, s, h⟩ := exTS
  obtain ⟨p, q, hq, hx, hp⟩ := inv2 h hw
  have ht : 0 ≤ t := by linarith [h.t1]
  have h1 := hp 1 0 1 zero_le_one le_rfl (by norm_num) (by linarith [h.s2]) (by linarith [h.t2])
  have h2 : (n : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast nat_le_abs hq hx
  have h3 : (n : ℝ) * t ^ k ≤ 1 := by
    have : (n : ℝ) * t ^ k ≤ |(p : ℝ)| * t ^ k := by gcongr
    linarith
  have h4 : ((n : ℝ) * t ^ k) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h3
  have t3 : t ^ 3 = 1 / 3 := by rw [← h.ts, ← h.tt]; ring
  rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul, t3, div_pow, one_pow, mul_one_div,
    div_le_one (by positivity)] at h4
  exact_mod_cast h4

/-! ### Upper bound, `b = 2` -/

lemma w1 : Writable 2 1 1 := by simpa using Writable.digit (b := 2) 1 le_rfl (by norm_num)
lemma w2 : Writable 2 2 2 := W.cast (w1.add w1) rfl (by norm_num)
lemma w3 : Writable 2 3 3 := W.cast (w2.add w1) rfl (by norm_num)

lemma step2 {k m : ℕ} (h : Writable 2 k (m : ℚ)) : Writable 2 (k + 2) ((2 * m : ℕ) : ℚ) :=
  W.cast (w2.mul h) (by omega) (by push_cast; ring)
lemma step3 {k m : ℕ} (h : Writable 2 k (m : ℚ)) : Writable 2 (k + 3) ((3 * m : ℕ) : ℚ) :=
  W.cast (w3.mul h) (by omega) (by push_cast; ring)
lemma stepS {k m : ℕ} (h : Writable 2 k (m : ℚ)) : Writable 2 (k + 1) ((m + 1 : ℕ) : ℚ) :=
  W.cast (h.add w1) (by omega) (by push_cast; ring)
lemma stepP {k m : ℕ} (h : Writable 2 k ((m + 1 : ℕ) : ℚ)) : Writable 2 (k + 1) (m : ℚ) :=
  W.cast (h.sub w1) (by omega) (by push_cast; ring)

lemma n1 : Writable 2 1 ((1 : ℕ) : ℚ) := by simpa using w1
lemma n2 : Writable 2 2 ((2 : ℕ) : ℚ) := by simpa using w2
lemma n3 : Writable 2 3 ((3 : ℕ) : ℚ) := by simpa using w3
lemma n4 : Writable 2 4 ((4 : ℕ) : ℚ) := step2 n2
lemma n5 : Writable 2 5 ((5 : ℕ) : ℚ) := stepS n4
lemma n6 : Writable 2 5 ((6 : ℕ) : ℚ) := step2 n3
lemma n7 : Writable 2 6 ((7 : ℕ) : ℚ) := stepS n6
lemma n12 : Writable 2 7 ((12 : ℕ) : ℚ) := step2 n6
lemma n11 : Writable 2 8 ((11 : ℕ) : ℚ) := stepP n12
lemma n13 : Writable 2 8 ((13 : ℕ) : ℚ) := stepS n12
lemma n22 : Writable 2 10 ((22 : ℕ) : ℚ) := step2 n11
lemma n33 : Writable 2 11 ((33 : ℕ) : ℚ) := step3 n11
lemma n66 : Writable 2 13 ((66 : ℕ) : ℚ) := step2 n33
lemma n67 : Writable 2 14 ((67 : ℕ) : ℚ) := stepS n66
lemma n8 : Writable 2 6 ((8 : ℕ) : ℚ) := step2 n4
lemma n16 : Writable 2 8 ((16 : ℕ) : ℚ) := step2 n8
lemma n32 : Writable 2 10 ((32 : ℕ) : ℚ) := step2 n16
lemma n64 : Writable 2 12 ((64 : ℕ) : ℚ) := step2 n32
lemma n65 : Writable 2 13 ((65 : ℕ) : ℚ) := stepS n64

lemma pow_step {k c u v w : ℕ} (h : 5 ^ 6 * 6 ^ k ≤ u ^ 6) (hc : 6 ^ c * u ^ 6 ≤ w ^ 6)
    (hv : w ≤ v) : 5 ^ 6 * 6 ^ (k + c) ≤ v ^ 6 := by
  calc 5 ^ 6 * 6 ^ (k + c) = 6 ^ c * (5 ^ 6 * 6 ^ k) := by rw [pow_add]; ring
    _ ≤ 6 ^ c * u ^ 6 := Nat.mul_le_mul_left _ h
    _ ≤ w ^ 6 := hc
    _ ≤ v ^ 6 := Nat.pow_le_pow_left hv 6

lemma upb2 (n : ℕ) : 3 ≤ n → n ≠ 11 → ∃ k, Writable 2 k (n : ℚ) ∧ 5 ^ 6 * 6 ^ k ≤ (5 * n - 1) ^ 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h11
    by_cases c3 : n = 3
    · subst c3; exact ⟨_, n3, by norm_num⟩
    by_cases c4 : n = 4
    · subst c4; exact ⟨_, n4, by norm_num⟩
    by_cases c5 : n = 5
    · subst c5; exact ⟨_, n5, by norm_num⟩
    by_cases c6 : n = 6
    · subst c6; exact ⟨_, n6, by norm_num⟩
    by_cases c7 : n = 7
    · subst c7; exact ⟨_, n7, by norm_num⟩
    by_cases c13 : n = 13
    · subst c13; exact ⟨_, n13, by norm_num⟩
    by_cases c22 : n = 22
    · subst c22; exact ⟨_, n22, by norm_num⟩
    by_cases c33 : n = 33
    · subst c33; exact ⟨_, n33, by norm_num⟩
    by_cases c65 : n = 65
    · subst c65; exact ⟨_, n65, by norm_num⟩
    by_cases c67 : n = 67
    · subst c67; exact ⟨_, n67, by norm_num⟩
    have hcase : (∃ m, n = 2 * m) ∨ (∃ m, n = 3 * m) ∨ (∃ m, n = 6 * m + 1) ∨
        (∃ m, n + 1 = 6 * m) := by
      have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have h6 := Nat.div_add_mod n 6
      by_cases a : n % 2 = 0
      · exact Or.inl ⟨n / 2, by omega⟩
      by_cases b : n % 3 = 0
      · exact Or.inr (Or.inl ⟨n / 3, by omega⟩)
      by_cases c : n % 6 = 1
      · exact Or.inr (Or.inr (Or.inl ⟨n / 6, by omega⟩))
      · have h5 : n % 6 = 5 := by
          have h2 : n % 6 % 2 = n % 2 := Nat.mod_mod_of_dvd n (by norm_num)
          have h3 : n % 6 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
          generalize n % 6 = r at *
          interval_cases r <;> omega
        exact Or.inr (Or.inr (Or.inr ⟨n / 6 + 1, by omega⟩))
    rcases hcase with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨k, hk, hp⟩ := ih m (by omega) (by omega) (by omega)
      refine ⟨k + 2, by rw [hm]; exact step2 hk,
        pow_step hp (w := 2 * (5 * m - 1)) ?_ (by omega)⟩
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num)
    · obtain ⟨k, hk, hp⟩ := ih m (by omega) (by omega) (by omega)
      refine ⟨k + 3, by rw [hm]; exact step3 hk,
        pow_step hp (w := 3 * (5 * m - 1)) ?_ (by omega)⟩
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num)
    · obtain ⟨k, hk, hp⟩ := ih m (by omega) (by omega) (by omega)
      refine ⟨k + 6, ?_, pow_step hp (w := 6 * (5 * m - 1)) (by rw [mul_pow]) (by omega)⟩
      exact W.cast (stepS (step2 (step3 hk))) (by omega) (by rw [hm]; push_cast; ring)
    · obtain ⟨k, hk, hp⟩ := ih m (by omega) (by omega) (by omega)
      refine ⟨k + 6, ?_, pow_step hp (w := 6 * (5 * m - 1)) (by rw [mul_pow]) (by omega)⟩
      refine W.cast (stepP (m := n) (W.cast (step2 (step3 hk)) rfl ?_)) (by omega) rfl
      rw [hm]; push_cast; ring

lemma upb2' {n : ℕ} (hn : 2 ≤ n) : ∃ k, Writable 2 k (n : ℚ) ∧ 6 ^ k ≤ n ^ 6 := by
  by_cases c2 : n = 2
  · subst c2; exact ⟨_, n2, by norm_num⟩
  by_cases c11 : n = 11
  · subst c11; exact ⟨_, n11, by norm_num⟩
  obtain ⟨k, hk, hp⟩ := upb2 n (by omega) c11
  refine ⟨k, hk, ?_⟩
  have h1 : (5 * n - 1) ^ 6 ≤ (5 * n) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  rw [mul_pow] at h1
  exact Nat.le_of_mul_le_mul_left (hp.trans h1) (by norm_num)

/-! ### Upper bound, `b = m + 1` -/

lemma upb {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    1 ≤ n → ∃ k, Writable (m + 1) (k + 1) (n : ℚ) ∧ m ^ k ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ m
    · exact ⟨0, W.cast (Writable.digit n hn (by omega)) rfl rfl, by simpa using Nat.one_le_pow _ _ hn⟩
    have hdm := Nat.div_add_mod n m
    have hr := Nat.mod_lt n (by omega : 0 < m)
    have hq : 1 ≤ n / m := Nat.div_pos (by omega) (by omega)
    have hlt : n / m < n := Nat.div_lt_self (by omega) (by omega)
    obtain ⟨k, hk, hp⟩ := ih _ hlt hq
    generalize n / m = q at *
    generalize n % m = r at *
    have w : Writable (m + 1) (k + 2) ((m * q : ℕ) : ℚ) :=
      W.cast ((Writable.digit (b := m + 1) m (by omega) (by omega)).mul hk) (by omega)
        (by push_cast; ring)
    have hb : m ^ (k + 2) ≤ n ^ 2 := by
      calc m ^ (k + 2) = m ^ 2 * m ^ k := by ring
        _ ≤ m ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ hp
        _ = (m * q) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    by_cases r0 : r = 0
    · refine ⟨k + 1, W.cast w rfl (by rw [← hdm, r0, add_zero]), le_trans ?_ hb⟩
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨k + 2, W.cast (w.add (Writable.digit (b := m + 1) r (by omega) (by omega))) rfl ?_, hb⟩
      rw [← hdm]; push_cast; ring

/-! ### Assembly -/

lemma compl_le {b k n : ℕ} (h : Writable b k (n : ℚ)) : complexity b n ≤ k := Nat.sInf_le h
lemma compl_mem {b k n : ℕ} (h : Writable b k (n : ℚ)) : Writable b (complexity b n) (n : ℚ) :=
  Nat.sInf_mem (s := {k | Writable b k (n : ℚ)}) ⟨k, h⟩

lemma three_pow (k : ℕ) : Writable 2 (3 * (k + 1)) ((3 ^ (k + 1) : ℕ) : ℚ) := by
  induction k with
  | zero => simpa using w3
  | succ k ih => exact W.cast (step3 ih) (by ring) (by push_cast; ring)

lemma dig_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Writable (m + 1) (k + 1) ((m ^ (k + 1) : ℕ) : ℚ) := by
  induction k with
  | zero => simpa using Writable.digit (b := m + 1) m hm (by omega)
  | succ k ih =>
    exact W.cast (ih.mul (Writable.digit (b := m + 1) m hm (by omega))) rfl (by push_cast; ring)

end OMA.P_mo_338650_c2

open OMA.S_mo_338650_c2 OMA.P_mo_338650_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_338650_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, hk, hp⟩ := upb2' hn
    have hl := low_2 (compl_mem hk)
    have hc := compl_le hk
    have n0 : (0 : ℝ) < n := by positivity
    have L0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    refine ⟨?_, ?_, ?_⟩
    · have : Real.logb 3 ((n : ℝ) ^ 3) ≤ complexity 2 n := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
        exact_mod_cast hl
      rwa [Real.logb_pow] at this
    · have : (k : ℝ) ≤ Real.logb 6 ((n : ℝ) ^ 6) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        exact_mod_cast hp
      rw [Real.logb_pow] at this
      have hc' : (complexity 2 n : ℝ) ≤ k := by exact_mod_cast hc
      push_cast at this
      linarith
    · have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have l6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
      have h : 2 * Real.log 2 < Real.log 6 := by
        have : Real.log ((2 : ℝ) ^ 2) < Real.log 6 := Real.log_lt_log (by norm_num) (by norm_num)
        rwa [Real.log_pow] at this
      rw [Real.logb, Real.logb, mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ l6 l2]
      nlinarith [mul_lt_mul_of_pos_left h L0]
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hw := three_pow j
    refine le_antisymm (compl_le hw) ?_
    have hl := low_2 (compl_mem hw)
    rw [← pow_mul] at hl
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp hl
    omega
  · intro b hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    refine ⟨?_, ?_⟩
    · intro n hn
      obtain ⟨k, hk, hp⟩ := upb hm n hn
      have hl := low_ge3 hm (compl_mem hk)
      have hc := compl_le hk
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have e : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
      rw [e]
      refine ⟨?_, ?_⟩
      · rw [Real.logb_le_iff_le_rpow hm1 n0, Real.rpow_natCast]
        exact_mod_cast hl
      · have : (k : ℝ) ≤ Real.logb m ((n : ℝ) ^ 2) := by
          rw [Real.le_logb_iff_rpow_le hm1 (by positivity), Real.rpow_natCast]
          exact_mod_cast hp
        rw [Real.logb_pow] at this
        have hc' : (complexity (m + 1) n : ℝ) ≤ k + 1 := by exact_mod_cast hc
        push_cast at this
        linarith
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hw := dig_pow (by omega : 1 ≤ m) j
      rw [Nat.add_sub_cancel]
      refine le_antisymm (compl_le hw) ?_
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp (low_ge3 hm (compl_mem hw))
