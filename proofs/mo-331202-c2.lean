import OMAStatements.S_mo_331202_c2

namespace OMA.P_mo_331202_c2

open OMA.S_mo_331202_c2 Filter Topology Real

/-- the critical angle -/
def Crit (n : ℕ) (m t : ℝ) : Prop :=
  0 < t ∧ (2 * (n : ℝ) + 1) * t ≤ π ∧ cos (n * t + t / 2) = m * cos (n * t - t / 2)

lemma cos_ratio {N : ℝ} (hN : 1 ≤ N) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : (2 * N + 1) * t ≤ π) :
    cos (N * t + t / 2) * cos (N * s - s / 2) < cos (N * s + s / 2) * cos (N * t - t / 2) := by
  have e1 : ∀ x : ℝ, cos (N * x + x / 2) =
      cos (N * x - x / 2) * cos x - sin (N * x - x / 2) * sin x := by
    intro x; rw [← cos_add]; congr 1; ring
  have ht0 : 0 < t := hs.trans hst
  have hNt : t ≤ N * t := by nlinarith
  have hNs : s ≤ N * s := by nlinarith
  have hNst : N * s - s / 2 ≤ N * t - t / 2 := by nlinarith
  have hb : N * t - t / 2 < π / 2 := by nlinarith
  have htp : t < π / 2 := by nlinarith
  have c1 : 0 < cos (N * t - t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
  have c2 : cos (N * t - t / 2) ≤ cos (N * s - s / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hNst
  have c3 : cos t < cos s := cos_lt_cos_of_nonneg_of_le_pi hs.le (by linarith) hst
  have s1 : sin (N * s - s / 2) ≤ sin (N * t - t / 2) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb.le hNst
  have s2 : sin s ≤ sin t := sin_le_sin_of_le_of_le_pi_div_two (by linarith) htp.le hst.le
  have s3 : 0 < sin s := sin_pos_of_pos_of_lt_pi hs (by linarith)
  have s4 : 0 ≤ sin (N * s - s / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [e1, e1]
  have h1 : sin (N * s - s / 2) * sin s ≤ sin (N * t - t / 2) * sin t :=
    mul_le_mul s1 s2 s3.le (s4.trans s1)
  have h2 : sin (N * s - s / 2) * sin s * cos (N * t - t / 2) ≤
      sin (N * t - t / 2) * sin t * cos (N * s - s / 2) :=
    mul_le_mul h1 c2 c1.le (le_trans (by positivity) h1)
  have h3 : 0 < cos (N * s - s / 2) * cos (N * t - t / 2) * (cos s - cos t) :=
    mul_pos (mul_pos (c1.trans_le c2) c1) (sub_pos.2 c3)
  nlinarith

lemma gpos {n : ℕ} (hn : 1 ≤ n) {m s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : (2 * (n : ℝ) + 1) * t ≤ π) (h : m * cos (n * t - t / 2) ≤ cos (n * t + t / 2)) :
    m * cos (n * s - s / 2) < cos (n * s + s / 2) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := cos_ratio hN hs hst ht
  have c1 : 0 < cos (n * t - t / 2) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith⟩
  have c2 : 0 < cos (n * s - s / 2) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith⟩
  nlinarith

lemma crit_exists {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    ∃ t, Crit n m t := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set b : ℝ := π / (2 * n + 1) with hb
  have hbpos : 0 < b := by positivity
  have hbe : (2 * (n : ℝ) + 1) * b = π := by rw [hb]; field_simp
  have hc : ContinuousOn (fun t : ℝ => cos (n * t + t / 2) - m * cos (n * t - t / 2))
      (Set.Icc 0 b) := by fun_prop
  have := intermediate_value_Icc' hbpos.le hc
  have hm : (0 : ℝ) ∈ Set.Icc (cos (n * b + b / 2) - m * cos (n * b - b / 2))
      (cos (n * 0 + 0 / 2) - m * cos (n * 0 - 0 / 2)) := by
    constructor
    · have : n * b + b / 2 = π / 2 := by linarith
      rw [this, cos_pi_div_two]
      have : 0 ≤ cos (n * b - b / 2) :=
        cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith⟩
      nlinarith
    · simp; exact h1.le
  obtain ⟨t, ht, h⟩ := this hm
  refine ⟨t, ?_, ?_, by simpa [sub_eq_zero] using h⟩
  · rcases ht.1.lt_or_eq with h2 | h2
    · exact h2
    · subst h2; simp at h; linarith
  · rw [← hbe]; have := ht.2; gcongr

/-- facts on the critical angle -/
lemma crit_facts {n : ℕ} (hn : 2 ≤ n) {m t : ℝ} (h : Crit n m t) :
    (2 : ℝ) ≤ n ∧ 0 < sin t ∧ 0 < sin (n * t) ∧ t < n * t ∧ n * t < π / 2 ∧ 0 < cos t := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : t < n * t := by nlinarith
  have a2 : n * t < π / 2 := by nlinarith
  exact ⟨hN, sin_pos_of_pos_of_lt_pi h1 (by linarith),
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), a1, a2,
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

lemma crit_anti {n : ℕ} (hn : 2 ≤ n) {m m' t t' : ℝ} (hm : m < m')
    (h : Crit n m t) (h' : Crit n m' t') : t' < t := by
  by_contra hc
  push Not at hc
  obtain ⟨hN, -, -, a1, a2, -⟩ := crit_facts hn h
  have c1 : 0 < cos (n * t - t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.1]⟩
  have : m' * cos (n * t - t / 2) ≤ cos (n * t + t / 2) := by
    rcases hc.lt_or_eq with h2 | h2
    · exact (gpos (by omega) h.1 h2 h'.2.1 h'.2.2.ge).le
    · subst h2; exact h'.2.2.ge
  rw [h.2.2] at this
  nlinarith

lemma sin_ratio (j : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : ((j : ℝ) + 2) * t ≤ π / 2) :
    sin (((j : ℝ) + 2) * t) * sin s < sin (((j : ℝ) + 2) * s) * sin t := by
  have key : ∀ k : ℕ, k ≤ j → sin (((k : ℝ) + 1) * t) * sin s ≤ sin (((k : ℝ) + 1) * s) * sin t →
      sin (((k : ℝ) + 2) * t) * sin s < sin (((k : ℝ) + 2) * s) * sin t := by
    intro k hk ih
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have ht0 := hs.trans hst
    have e : ∀ x : ℝ, sin (((k : ℝ) + 2) * x) =
        sin (((k : ℝ) + 1) * x) * cos x + cos (((k : ℝ) + 1) * x) * sin x := by
      intro x; rw [← sin_add]; congr 1; ring
    have b1 : ((k : ℝ) + 1) * t ≤ π / 2 := by nlinarith
    have b2 : t ≤ π / 2 := by nlinarith
    have b3 : ((k : ℝ) + 1) * s < ((k : ℝ) + 1) * t := by gcongr
    have b4 : 0 < ((k : ℝ) + 1) * s := by positivity
    have c1 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith, b2⟩
    have c2 : cos t < cos s := cos_lt_cos_of_nonneg_of_le_pi hs.le (by linarith) hst
    have c3 : cos (((k : ℝ) + 1) * t) ≤ cos (((k : ℝ) + 1) * s) :=
      cos_le_cos_of_nonneg_of_le_pi b4.le (by linarith) b3.le
    have s1 : 0 < sin s := sin_pos_of_pos_of_lt_pi hs (by linarith)
    have s2 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
    have s3 : 0 < sin (((k : ℝ) + 1) * s) := sin_pos_of_pos_of_lt_pi b4 (by linarith [pi_pos])
    rw [e, e]
    have i1 := mul_le_mul_of_nonneg_right ih c1
    have i2 := mul_lt_mul_of_pos_left c2 (mul_pos s3 s2)
    have i3 := mul_le_mul_of_nonneg_right c3 (mul_pos s1 s2).le
    nlinarith
  have all : ∀ k : ℕ, k ≤ j → sin (((k : ℝ) + 1) * t) * sin s ≤ sin (((k : ℝ) + 1) * s) * sin t := by
    intro k
    induction k with
    | zero => intro _; simp [mul_comm]
    | succ k ih =>
      intro hk
      have := (key k (by omega) (ih (by omega))).le
      push_cast
      have e : (k : ℝ) + 1 + 1 = k + 2 := by ring
      rwa [e]
  exact key j le_rfl (all j le_rfl)

/-! ### values on circles -/

lemma polar_pow (r t : ℝ) (j : ℕ) :
    ((r : ℂ) * Complex.exp (t * Complex.I)) ^ j =
      ((r ^ j * cos (j * t) : ℝ) : ℂ) + ((r ^ j * sin (j * t) : ℝ) : ℂ) * Complex.I := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have : (j : ℂ) * (t * Complex.I) = ((j * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  push_cast
  ring

lemma comb (a b c a' b' c' m α : ℝ) :
    (((a : ℂ) + a' * Complex.I) - (1 + (m : ℂ)) * (b + b' * Complex.I) + m * (c + c' * Complex.I)
      + (1 - (m : ℂ)) * α).re = a - (1 + m) * b + m * c + (1 - m) * α ∧
    (((a : ℂ) + a' * Complex.I) - (1 + (m : ℂ)) * (b + b' * Complex.I) + m * (c + c' * Complex.I)
      + (1 - (m : ℂ)) * α).im = a' - (1 + m) * b' + m * c' := by
  constructor <;> simp

lemma p_re_im {n : ℕ} (hn : 1 ≤ n) (m α r t : ℝ) :
    (p n m α ((r : ℂ) * Complex.exp (t * Complex.I))).re =
      r ^ (n - 1) * (r ^ 2 * cos (n * t + t) - (1 + m) * (r * cos (n * t)) + m * cos (n * t - t))
        + (1 - m) * α ∧
    (p n m α ((r : ℂ) * Complex.exp (t * Complex.I))).im =
      r ^ (n - 1) * (r ^ 2 * sin (n * t + t) - (1 + m) * (r * sin (n * t)) + m * sin (n * t - t)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold p
  rw [polar_pow, polar_pow, polar_pow]
  have e1 : ((k + 1 + 1 : ℕ) : ℝ) * t = ((k + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
  have e2 : ((k + 1 - 1 : ℕ) : ℝ) * t = ((k + 1 : ℕ) : ℝ) * t - t := by
    simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [e1, e2]
  simp only [Nat.add_sub_cancel]
  constructor
  · rw [(comb _ _ _ _ _ _ _ _).1]; ring
  · rw [(comb _ _ _ _ _ _ _ _).2]; ring

lemma sin_forms (N t : ℝ) :
    sin (N + t) - sin N = 2 * sin (t / 2) * cos (N + t / 2) ∧
    sin N - sin (N - t) = 2 * sin (t / 2) * cos (N - t / 2) := by
  constructor
  · have := sin_sub_sin (N + t) N
    rw [this]; congr 2 <;> ring_nf
  · have := sin_sub_sin N (N - t)
    rw [this]; congr 2 <;> ring_nf

/-- positivity of the imaginary part in the sector below the critical angle -/
lemma im_pos {n : ℕ} (hn : 2 ≤ n) {m t0 t r α : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc : Crit n m t0) (ht : 0 < t) (htt : t < t0) (hr : 1 ≤ r) :
    0 < (p n m α ((r : ℂ) * Complex.exp (t * Complex.I))).im := by
  rw [(p_re_im (by omega) m α r t).2]
  obtain ⟨hN, -, -, a1, a2, -⟩ := crit_facts hn hc
  have g := gpos (by omega) ht htt hc.2.1 hc.2.2.ge
  have hNt : (n : ℝ) * t < n * t0 := by gcongr
  have hNt' : t < n * t := by nlinarith
  obtain ⟨f1, f2⟩ := sin_forms (n * t) t
  have s0 : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c1 : 0 < cos (n * t - t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sC : 0 ≤ sin (n * t - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q1 : 0 < sin (n * t + t) - sin (n * t) - m * (sin (n * t) - sin (n * t - t)) := by
    rw [f1, f2]
    have := mul_lt_mul_of_pos_left g (show 0 < 2 * sin (t / 2) by positivity)
    linarith
  have hBC : 0 ≤ sin (n * t) - sin (n * t - t) := by rw [f2]; positivity
  have hmBC := mul_nonneg hm0 hBC
  have hmC : m * sin (n * t - t) ≤ sin (n * t - t) := by nlinarith
  have hA : 0 ≤ sin (n * t + t) := by linarith
  apply mul_pos (by positivity)
  have h3 : 0 ≤ (r - 1) * ((r + 1) * sin (n * t + t) - (1 + m) * sin (n * t)) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ (r - 1) * sin (n * t + t) := mul_nonneg (by linarith) hA
    linarith
  nlinarith

/-- critical value -/
lemma crit_value {n : ℕ} (hn : 2 ≤ n) {m t : ℝ} (hc : Crit n m t) (α : ℝ) :
    p n m α (Complex.exp (t * Complex.I)) =
      (((1 - m) * (α - sin t / sin (n * t)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := p_re_im (n := n) (by omega) m α 1 t
  simp only [Complex.ofReal_one, one_mul, one_pow] at h1 h2
  obtain ⟨hN, s1, s2, a1, a2, -⟩ := crit_facts hn hc
  obtain ⟨f1, f2⟩ := sin_forms (n * t) t
  have G : sin (n * t + t) - (1 + m) * sin (n * t) + m * sin (n * t - t) = 0 := by
    have := hc.2.2
    linear_combination f1 - m * f2 + 2 * sin (t / 2) * this
  apply Complex.ext
  · rw [h1, Complex.ofReal_re]
    have : cos (n * t + t) - (1 + m) * cos (n * t) + m * cos (n * t - t) =
        - (1 - m) * (sin t / sin (n * t)) := by
      have e : sin t / sin (n * t) * sin (n * t) = sin t := div_mul_cancel₀ _ s2.ne'
      rw [sin_add, sin_sub] at G
      rw [cos_add, cos_sub]
      apply mul_right_cancel₀ s2.ne'
      linear_combination cos (n * t) * G - (1 - m) * sin t * sin_sq_add_cos_sq (n * t)
        + (1 - m) * e
    rw [this]; ring
  · rw [h2, Complex.ofReal_im]; exact G

lemma normcmp {z w : ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw : ‖w‖ = 1) (_hw0 : 0 ≤ w.re)
    (hz : 1 ≤ ‖z‖) (h : z.re ≤ ‖z‖ * w.re) :
    ‖w - t‖ ≤ ‖z - t‖ ∧ (1 < ‖z‖ → ‖w - t‖ < ‖z - t‖) := by
  have e : ∀ x : ℂ, ‖x - t‖ ^ 2 = ‖x‖ ^ 2 - 2 * t * x.re + t ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hw1 : w.re ≤ 1 := hw ▸ Complex.re_le_norm w
  have h1 : t * z.re ≤ t * (‖z‖ * w.re) := by gcongr
  have h2 : t * w.re ≤ 1 := by nlinarith
  have h3 : 0 ≤ (‖z‖ - 1) * (1 - t * w.re) := mul_nonneg (by linarith) (by linarith)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [e, e, hw]; nlinarith
  · intro hz'
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [e, e, hw]; nlinarith

lemma p_factor {n : ℕ} (hn : 1 ≤ n) (m α : ℝ) (z : ℂ) :
    p n m α z = z ^ (n - 1) * (z - (1 : ℝ)) * (z - m) + (((1 - m) * α : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold p
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

lemma p_conj (n : ℕ) (m α : ℝ) (z : ℂ) :
    p n m α ((starRingEnd ℂ) z) = (starRingEnd ℂ) (p n m α z) := by
  simp [p]

/-- no root outside up to the critical value -/
lemma inside {n : ℕ} (hn : 2 ≤ n) {m t0 α : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc : Crit n m t0) (ha : 0 < α) (hle : α ≤ sin t0 / sin (n * t0)) {z : ℂ}
    (hz : p n m α z = 0) (hz1 : 1 ≤ ‖z‖) : ‖z‖ = 1 ∧ α = sin t0 / sin (n * t0) := by
  wlog him : 0 ≤ z.im generalizing z
  · have := this (z := (starRingEnd ℂ) z) (by rw [p_conj, hz, map_zero]) (by simpa using hz1)
      (by simp; linarith)
    simpa using this
  obtain ⟨hN, s1, s2, a1, a2, cp⟩ := crit_facts hn hc
  have hzp : ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have ha0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 him
  have hapi := Complex.arg_le_pi z
  have hcpos : 0 < (1 - m) * α := mul_pos (by linarith) ha
  rcases lt_or_ge (Complex.arg z) t0 with hlt | hge
  · exfalso
    rcases ha0.lt_or_eq with h0 | h0
    · have := im_pos (α := α) hn hm0 hm1 hc h0 hlt hz1
      rw [hzp, hz] at this
      simp at this
    · rw [← h0] at hzp
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hzp
      rw [← hzp, p_factor (by omega)] at hz
      have h3 : ‖z‖ ^ (n - 1) * (‖z‖ - 1) * (‖z‖ - m) + (1 - m) * α = 0 := by exact_mod_cast hz
      have : 0 ≤ ‖z‖ ^ (n - 1) * (‖z‖ - 1) * (‖z‖ - m) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      linarith
  · set w : ℂ := Complex.exp (t0 * Complex.I) with hw
    have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t0
    have hwre : w.re = cos t0 := Complex.exp_ofReal_mul_I_re t0
    have hzre : z.re ≤ ‖z‖ * w.re := by
      have : z.re = ‖z‖ * cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
      rw [this, hwre]
      gcongr
      exact cos_le_cos_of_nonneg_of_le_pi hc.1.le hapi hge
    have n1 := normcmp zero_le_one le_rfl hwn (hwre ▸ cp.le) hz1 hzre
    have n2 := normcmp hm0 hm1.le hwn (hwre ▸ cp.le) hz1 hzre
    have vz : ‖z‖ ^ (n - 1) * ‖z - (1 : ℝ)‖ * ‖z - m‖ = (1 - m) * α := by
      rw [p_factor (by omega)] at hz
      have := eq_neg_of_add_eq_zero_left hz
      rw [← norm_pow, ← norm_mul, ← norm_mul, this, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hcpos.le]
    have hcpos' : 0 < (1 - m) * (sin t0 / sin (n * t0)) :=
      mul_pos (by linarith) (div_pos s1 s2)
    have vw : ‖w - (1 : ℝ)‖ * ‖w - m‖ = (1 - m) * (sin t0 / sin (n * t0)) := by
      have := crit_value hn hc (sin t0 / sin (n * t0))
      rw [sub_self, mul_zero, ← hw, p_factor (by omega)] at this
      have := eq_neg_of_add_eq_zero_left (this.trans Complex.ofReal_zero)
      have h5 := congrArg norm this
      rw [norm_mul, norm_mul, norm_pow, hwn, one_pow, one_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hcpos'.le] at h5
      exact h5
    have hpw : 1 ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
    have hge' : ‖w - (1 : ℝ)‖ * ‖w - m‖ ≤ ‖z - (1 : ℝ)‖ * ‖z - m‖ :=
      mul_le_mul n1.1 n2.1 (norm_nonneg _) (norm_nonneg _)
    have hge2 : ‖z - (1 : ℝ)‖ * ‖z - m‖ ≤ ‖z‖ ^ (n - 1) * ‖z - (1 : ℝ)‖ * ‖z - m‖ := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hpw
    have hal : (1 - m) * α ≤ (1 - m) * (sin t0 / sin (n * t0)) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hgt : 1 < ‖z‖ := lt_of_le_of_ne hz1 (Ne.symm hne)
      have : ‖w - (1 : ℝ)‖ * ‖w - m‖ < ‖z - (1 : ℝ)‖ * ‖z - m‖ :=
        mul_lt_mul'' (n1.2 hgt) (n2.2 hgt) (norm_nonneg _) (norm_nonneg _)
      linarith
    · have : (1 - m) * α = (1 - m) * (sin t0 / sin (n * t0)) := by linarith
      exact mul_left_cancel₀ (by linarith) this

/-! ### a root outside above the critical value -/

lemma re_pos {z a : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ ≤ 1) (hne : z ≠ a) :
    0 < (z * (1 / (z - a))).re := by
  have h0 : 0 < Complex.normSq (z - a) := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]; norm_num
  have h2 : a.re * a.re + a.im * a.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg a]
  have h3 := h0
  rw [Complex.normSq_apply] at h3
  simp only [Complex.sub_re, Complex.sub_im] at h3
  have : (z * (1 / (z - a))).re =
      (z.re * (z.re - a.re) + z.im * (z.im - a.im)) / Complex.normSq (z - a) := by
    simp [Complex.mul_re, Complex.inv_re, Complex.inv_im]; ring
  rw [this]
  apply div_pos _ h0
  nlinarith

lemma sum_re_pos {z : ℂ} (hz : ‖z‖ = 1) (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a‖ ≤ 1 ∧ z ≠ a) :
    0 ≤ (z * (s.map (fun a => 1 / (z - a))).sum).re ∧
    (s ≠ 0 → 0 < (z * (s.map (fun a => 1 / (z - a))).sum).re) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have i := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have j := h a (Multiset.mem_cons_self a s)
    have k := re_pos hz j.1 j.2
    have : 0 < (z * ((a ::ₘ s).map (fun a => 1 / (z - a))).sum).re := by
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.add_re]
      linarith [i.1]
    exact ⟨this.le, fun _ => this⟩

open Polynomial in
lemma outside {n : ℕ} (hn : 2 ≤ n) {m t0 α : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc : Crit n m t0) (ha : 0 < α) (hlt : sin t0 / sin (n * t0) < α) :
    ∃ z : ℂ, p n m α z = 0 ∧ 1 < ‖z‖ := by
  by_contra hcon
  push Not at hcon
  let P : ℂ[X] := X ^ (n + 1) - C (1 + (m : ℂ)) * X ^ n + C (m : ℂ) * X ^ (n - 1)
    + C ((1 - (m : ℂ)) * (α : ℂ))
  have hP : ∀ z, P.eval z = p n m α z := by intro z; simp [P, p]
  have hco : P.coeff (n + 1) = 1 := by
    simp only [P, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]
    split_ifs <;> first | contradiction | omega | ring
  have hdeg : n + 1 ≤ P.natDegree :=
    le_natDegree_of_ne_zero (by rw [hco]; exact one_ne_zero)
  have hroots : P.roots ≠ 0 := by
    intro h
    have := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [h, Multiset.card_zero] at this
    omega
  let h : ℝ → ℂ := fun t => P.eval (Complex.exp (t * Complex.I))
  have hslit : ∀ t ∈ Set.Icc 0 t0, h t ∈ Complex.slitPlane := by
    intro t ht
    simp only [h, hP]
    rw [Complex.mem_slitPlane_iff]
    rcases ht.1.lt_or_eq with h0 | h0
    · rcases ht.2.lt_or_eq with h2 | h2
      · right
        have := im_pos (α := α) hn hm0 hm1 hc h0 h2 le_rfl
        simp only [Complex.ofReal_one, one_mul] at this
        exact this.ne'
      · left
        rw [h2, crit_value hn hc, Complex.ofReal_re]
        exact mul_pos (by linarith) (by linarith)
    · left
      rw [← h0, p_factor (by omega)]
      simp
      exact mul_pos (by linarith) ha
  have hder : ∀ t : ℝ, HasDerivAt h
      (P.derivative.eval (Complex.exp (t * Complex.I)) * (Complex.exp (t * Complex.I) * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      simpa using h2.cexp
    exact (P.hasDerivAt _).comp t h1
  have hg : ∀ t ∈ Set.Icc 0 t0, HasDerivAt (fun t => (Complex.log (h t)).im)
      ((P.derivative.eval (Complex.exp (t * Complex.I)) * (Complex.exp (t * Complex.I) * Complex.I))
        / h t).im t := by
    intro t ht
    have := (hder t).clog_real (hslit t ht)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t this)
  have hends : (Complex.log (h 0)).im = (Complex.log (h t0)).im := by
    have e1 : h 0 = (((1 - m) * α : ℝ) : ℂ) := by
      simp only [h, hP]; rw [p_factor (by omega)]; simp
    have e2 : h t0 = (((1 - m) * (α - sin t0 / sin (n * t0)) : ℝ) : ℂ) := by
      simp only [h, hP]; rw [crit_value hn hc]
    rw [e1, e2, Complex.log_im, Complex.log_im, Complex.arg_ofReal_of_nonneg,
      Complex.arg_ofReal_of_nonneg]
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) ha.le
  obtain ⟨t, ht, hzero⟩ := exists_hasDerivAt_eq_zero hc.1
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) hends
    (fun t ht => hg t (Set.Ioo_subset_Icc_self ht))
  have hne : h t ≠ 0 := Complex.slitPlane_ne_zero (hslit t (Set.Ioo_subset_Icc_self ht))
  have hz1 : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hld := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero (x := Complex.exp (t * Complex.I)) hne
  have hP0 : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hpos := (sum_re_pos hz1 P.roots (by
    intro a ha'
    have hra : P.eval a = 0 := (Polynomial.mem_roots hP0).1 ha'
    refine ⟨hcon a (by rw [← hP]; exact hra), ?_⟩
    rintro rfl
    exact hne hra)).2 hroots
  rw [← hld] at hpos
  have : ((P.derivative.eval (Complex.exp (t * Complex.I)) *
      (Complex.exp (t * Complex.I) * Complex.I)) / h t) =
      (Complex.exp (t * Complex.I) * (P.derivative.eval (Complex.exp (t * Complex.I)) /
        P.eval (Complex.exp (t * Complex.I)))) * Complex.I := by
    simp only [h]; ring
  rw [this, Complex.mul_I_im] at hzero
  linarith

lemma threshold {n : ℕ} (hn : 2 ≤ n) {m t0 α : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc : Crit n m t0) (ha : 0 < α) :
    MaxRootModulus n m α 1 ↔ α = sin t0 / sin (n * t0) := by
  constructor
  · rintro ⟨⟨z, hz, hz1⟩, hub⟩
    rcases le_or_gt α (sin t0 / sin (n * t0)) with h | h
    · exact (inside hn hm0 hm1 hc ha h hz hz1.ge).2
    · obtain ⟨w, hw, hw1⟩ := outside hn hm0 hm1 hc ha h
      exact absurd (hub ⟨w, hw, rfl⟩) (not_le.2 hw1)
  · intro h
    refine ⟨⟨Complex.exp (t0 * Complex.I), ?_, Complex.norm_exp_ofReal_mul_I t0⟩, ?_⟩
    · rw [crit_value hn hc, h]; simp
    · rintro s ⟨z, hz, rfl⟩
      by_contra hgt
      push Not at hgt
      exact hgt.ne' (inside hn hm0 hm1 hc ha h.le hz hgt.le).1

/-! ### limits -/

lemma lim_sin : Tendsto (fun t : ℝ => sin t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_sin 0).tendsto_slope_zero_right
  simp only [zero_add, sin_zero, sub_zero, cos_zero, smul_eq_mul] at h
  exact h.congr (fun t => by ring)

lemma lim_F (q : ℝ) : Tendsto (fun t : ℝ => cos (arctan (q * tan (t / 2))) / sin t - 1 / t
    + 2 / π * (arctan (q * tan (t / 2)) / t - q / 2)) (𝓝[>] 0) (𝓝 0) := by
  have d0 : HasDerivAt (fun t : ℝ => arctan (q * tan (t / 2))) (q / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
    have h2 : HasDerivAt tan (1 / cos ((0 : ℝ) / 2) ^ 2) ((0 : ℝ) / 2) :=
      hasDerivAt_tan (by simp)
    have h3 := ((h2.comp 0 h1).const_mul q).arctan
    refine h3.congr_deriv ?_
    simp; ring
  have L1 : Tendsto (fun t : ℝ => arctan (q * tan (t / 2)) / t) (𝓝[>] 0) (𝓝 (q / 2)) := by
    have h := d0.tendsto_slope_zero_right
    simp only [zero_add, zero_div, tan_zero, mul_zero, arctan_zero, sub_zero, smul_eq_mul] at h
    exact h.congr (fun t => by ring)
  have L2 : Tendsto (fun t : ℝ => (cos (arctan (q * tan (t / 2))) - 1) / t) (𝓝[>] 0) (𝓝 0) := by
    have h := d0.cos.tendsto_slope_zero_right
    simp only [zero_add, zero_div, tan_zero, mul_zero, arctan_zero, cos_zero, sin_zero, neg_zero,
      zero_mul, smul_eq_mul] at h
    exact h.congr (fun t => by ring)
  have L3 : Tendsto (fun t : ℝ => (t - sin t) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => t / 4) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t / 4) (𝓝 0) (𝓝 (0 / 4)) := by
        exact (continuous_id.div_const 4).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hev] with t ht
      have := sin_lt ht.1
      exact div_nonneg (by linarith) (by positivity)
    · filter_upwards [hev] with t ht
      have := sin_gt_sub_cube ht.1
      have h3 := pow_pos ht.1 3
      rw [div_le_iff₀ (by have := ht.1; positivity)]
      nlinarith
  have L4 : Tendsto (fun t : ℝ => (sin t / t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using lim_sin.inv₀ one_ne_zero
  have L := ((L2.add L3).mul L4).add ((L1.sub_const (q / 2)).const_mul (2 / π))
  simp only [add_zero, zero_mul, sub_self, mul_zero] at L
  refine L.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have := ht.1.ne'
  have := hs.ne'
  congr 1
  field_simp
  ring

lemma crit_identity {n : ℕ} (hn : 2 ≤ n) {m t : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hc : Crit n m t) :
    1 / (sin t / sin (n * t)) - (2 / π * ((n : ℝ) - 1) + (3 - m) / (π * (1 - m))) =
    cos (arctan ((1 + m) / (1 - m) * tan (t / 2))) / sin t - 1 / t
    + 2 / π * (arctan ((1 + m) / (1 - m) * tan (t / 2)) / t - (1 + m) / (1 - m) / 2) := by
  obtain ⟨hN, s1, s2, a1, a2, cp⟩ := crit_facts hn hc
  have ht := hc.1
  have hm : 1 - m ≠ 0 := by linarith
  have c2 : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd : arctan ((1 + m) / (1 - m) * tan (t / 2)) = π / 2 - n * t := by
    have : (1 + m) / (1 - m) * tan (t / 2) = tan (π / 2 - n * t) := by
      rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
      have h := hc.2.2
      rw [cos_add, cos_sub] at h
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hm c2.ne') s2.ne']
      linear_combination -h
    rw [this, arctan_tan (by linarith) (by linarith)]
  rw [hd, cos_pi_div_two_sub]
  have := pi_pos.ne'
  field_simp
  ring

lemma ratio_quad {m t : ℝ} (hc : Crit 2 m t) :
    (1 / (sin t / sin ((2 : ℕ) * t))) ^ 2 - (1 + m) * (1 / (sin t / sin ((2 : ℕ) * t))) - (1 - m) = 0 := by
  obtain ⟨hN, s1, s2, a1, a2, cp⟩ := crit_facts le_rfl hc
  obtain ⟨f1, f2⟩ := sin_forms ((2 : ℕ) * t) t
  have G : sin ((2 : ℕ) * t + t) - (1 + m) * sin ((2 : ℕ) * t) + m * sin ((2 : ℕ) * t - t) = 0 := by
    have := hc.2.2
    linear_combination f1 - m * f2 + 2 * sin (t / 2) * this
  have e : 1 / (sin t / sin ((2 : ℕ) * t)) = 2 * cos t := by
    rw [Nat.cast_ofNat, sin_two_mul]; field_simp
  rw [e]
  have e3 : ((2 : ℕ) : ℝ) * t + t = 3 * t := by push_cast; ring
  have e1 : ((2 : ℕ) : ℝ) * t - t = t := by push_cast; ring
  rw [e3, e1, Nat.cast_ofNat, sin_two_mul, sin_three_mul] at G
  apply mul_left_cancel₀ s1.ne'
  linear_combination G + 4 * sin t * sin_sq_add_cos_sq t

open Classical in
/-- chosen critical angle -/
noncomputable def th (n : ℕ) (m : ℝ) : ℝ :=
  if h : ∃ t, Crit n m t then h.choose else 0

lemma th_spec {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) : Crit n m (th n m) := by
  have h := crit_exists (n := n) (by omega) h0 h1
  unfold th
  rw [dif_pos h]
  exact h.choose_spec

lemma lim_tau {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    Tendsto (fun n : ℕ => 1 / (sin (th n m) / sin (n * th n m)) -
      (2 / π * ((n : ℝ) - 1) + (3 - m) / (π * (1 - m)))) atTop (𝓝 0) := by
  have hth : Tendsto (fun n : ℕ => th n m) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hu : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat π
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn using (th_spec hn h0 h1).1.le
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hc := th_spec hn h0 h1
        have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [le_div_iff₀ (by linarith)]
        have := hc.1
        nlinarith [hc.2.1]
    · filter_upwards [eventually_ge_atTop 2] with n hn using (th_spec hn h0 h1).1
  refine ((lim_F ((1 + m) / (1 - m))).comp hth).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (crit_identity hn h0 h1 (th_spec hn h0 h1)).symm

lemma lim_m {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℝ => 1 / (sin (th n m) / sin (n * th n m))) (𝓝[<] 1) (𝓝 (n : ℝ)) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hev : ∀ᶠ m : ℝ in 𝓝[<] 1, 0 ≤ m ∧ m < 1 := by
    filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with m hm using hm
  have hth : Tendsto (fun m : ℝ => th n m) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hu : Tendsto (fun m : ℝ => √(π ^ 2 * (1 - m) / 2)) (𝓝[<] 1) (𝓝 0) := by
        have : Continuous (fun m : ℝ => √(π ^ 2 * (1 - m) / 2)) := by fun_prop
        have := this.tendsto 1
        simp only [sub_self, mul_zero, zero_div, sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
      · filter_upwards [hev] with m hm using (th_spec hn hm.1 hm.2).1.le
      · filter_upwards [hev] with m hm
        have hc := th_spec hn hm.1 hm.2
        obtain ⟨-, s1, s2, a1, a2, cp⟩ := crit_facts hn hc
        have ht := hc.1
        have h := hc.2.2
        set t := th n m
        apply le_sqrt_of_sq_le
        have j : 2 / π * (t / 2) ≤ sin (t / 2) := mul_le_sin (by linarith) (by linarith)
        have k : sin (t / 2) ≤ sin (n * t) :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith) a2.le (by linarith)
        have j0 : 0 < 2 / π * (t / 2) := by positivity
        have l : (1 - m) * cos (n * t - t / 2) = 2 * sin (n * t) * sin (t / 2) := by
          rw [sub_mul, ← h, cos_add, cos_sub]; ring
        have l2 : (1 - m) * cos (n * t - t / 2) ≤ 1 - m := by
          have := cos_le_one (n * t - t / 2)
          nlinarith [hm.2]
        have l3 : (2 / π * (t / 2)) * (2 / π * (t / 2)) ≤ sin (n * t) * sin (t / 2) :=
          mul_le_mul (j.trans k) j j0.le s2.le
        have l4 : (2 / π * (t / 2)) * (2 / π * (t / 2)) = t ^ 2 / π ^ 2 := by field_simp
        rw [l4] at l3
        have l5 : t ^ 2 / π ^ 2 ≤ (1 - m) / 2 := by linarith
        rw [div_le_iff₀ (by positivity)] at l5
        linarith
    · filter_upwards [hev] with m hm using (th_spec hn hm.1 hm.2).1
  have hr : Tendsto (fun t : ℝ => 1 / (sin t / sin (n * t))) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    have h1 : HasDerivAt (fun t : ℝ => sin (n * t)) (n : ℝ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).sin
      simpa using this
    have h2 := h1.tendsto_slope_zero_right
    simp only [zero_add, mul_zero, sin_zero, sub_zero, smul_eq_mul] at h2
    have h3 := h2.div lim_sin one_ne_zero
    rw [div_one] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    simp only [Pi.div_apply]
    field_simp
  exact hr.comp hth

lemma not_exact {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    ¬ ∃ a : ℝ, ∀ n : ℕ, 2 ≤ n →
      1 / (sin (th n m) / sin (n * th n m)) = a * ((n : ℝ) - 1) + 1 := by
  rintro ⟨a, ha⟩
  have L := lim_tau h0 h1
  have L' : Tendsto (fun n : ℕ => (a - 2 / π) * ((n : ℝ) - 1) + (1 - (3 - m) / (π * (1 - m))))
      atTop (𝓝 0) := by
    refine L.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [ha n hn]; ring
  have L2 := ((tendsto_add_atTop_iff_nat 1).2 L').sub L'
  have e1 : a - 2 / π = 0 := by
    rw [sub_zero] at L2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => ?_)) L2
    push_cast; ring
  have e2 : 1 - (3 - m) / (π * (1 - m)) = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => ?_)) L'
    rw [e1]; ring
  have hq := ratio_quad (th_spec le_rfl h0 h1)
  rw [ha 2 le_rfl] at hq
  have ea : a = 2 / π := by linarith
  rw [ea] at hq
  have p0 := pi_pos
  have hm : 1 - m ≠ 0 := by linarith
  have q1 : π * (1 - m) = 3 - m := by
    field_simp at e2; linarith
  have q2 : 4 + 2 * π - π ^ 2 = m * (2 * π) := by
    push_cast at hq
    field_simp at hq
    nlinarith
  have q3 : π ^ 3 - π ^ 2 - 8 * π + 4 = 0 := by
    have : m * (π - 1) = π - 3 := by linarith
    linear_combination (1 - π) * q2 - 2 * π * this
  have b1 := pi_gt_d4
  have b2 := pi_lt_d2
  nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 b1), mul_pos (sub_pos.2 b1) p0]

end OMA.P_mo_331202_c2

open OMA.P_mo_331202_c2 OMA.S_mo_331202_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_331202_c2.main := by
  refine ⟨fun n m => Real.sin (th n m) / Real.sin (n * th n m), ?_, ?_, ?_, ?_, ?_⟩
  · intro n m hn h0 h1
    have hc := th_spec hn h0 h1
    obtain ⟨-, s1, s2, -⟩ := crit_facts hn hc
    exact ⟨div_pos s1 s2, fun α ha => threshold hn h0 h1 hc ha⟩
  · intro n hn
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · intro m hm
      have hc := th_spec hn hm.1 hm.2
      obtain ⟨-, s1, s2, a1, a2, -⟩ := crit_facts hn hc
      apply div_pos _ (by linarith)
      rw [one_div_div, sub_pos, one_lt_div s1]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hc.1, Real.pi_pos]) a2.le a1
    · intro m hm m' hm' hlt
      have hc := th_spec hn hm.1 hm.2
      have hc' := th_spec hn hm'.1 hm'.2
      have hl := crit_anti hn hlt hc hc'
      obtain ⟨-, s1, s2, a1, a2, -⟩ := crit_facts hn hc
      obtain ⟨-, s1', s2', -⟩ := crit_facts hn hc'
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      have := sin_ratio j hc'.1 hl (by push_cast at a2; exact a2.le)
      have h2 : 1 / (Real.sin (th (j + 2) m) / Real.sin (((j + 2 : ℕ) : ℝ) * th (j + 2) m)) <
          1 / (Real.sin (th (j + 2) m') / Real.sin (((j + 2 : ℕ) : ℝ) * th (j + 2) m')) := by
        rw [one_div_div, one_div_div, div_lt_div_iff₀ s1 s1']
        push_cast
        exact this
      have h3 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) - 1 := by linarith
      simp only
      gcongr
  · intro m hm
    exact not_exact hm.1 hm.2
  · intro m hm
    exact lim_tau hm.1 hm.2
  · intro n hn
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have := ((lim_m hn).sub_const 1).div_const ((n : ℝ) - 1)
    rwa [div_self (by linarith)] at this
