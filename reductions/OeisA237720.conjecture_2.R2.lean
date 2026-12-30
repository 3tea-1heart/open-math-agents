import FormalConjectures.OEIS.«237720»

-- Reduction OeisA237720.conjecture_2.R2
-- Credit: @SirMacke

/-!
# A237720, conjecture 2, from an explicit prime gap bound

`a n` counts the primes `p ≤ (n + 1) / 2` with `⌊√(n - p)⌋` prime. Everything except the size of
prime gaps is proved here. The two inputs are

* `H1`: for `10 ^ 5 ≤ x < 10 ^ 9` some prime `p ≤ x` has `(x - p) ^ 2 ≤ x` (a finite check: the
  largest gap between primes below `10 ^ 9` is `282`);
* `H2`: for `x ≥ 10 ^ 9` some prime `p ≤ x` has `x - p ≤ √x * log x`, the shape of the explicit
  prime gap bounds known under the Riemann hypothesis (Carneiro, Milinovich and Soundararajan,
  arXiv:1708.04122, Theorem 5).

No verified table of prime gaps beyond `10 ^ 9` is needed.

* `n ≤ 120`: kernel evaluation of `a`.
* `121 ≤ n < 40507`: a kernel-checked list of pairs of witnesses.
* larger `n`, with `s = ⌊√(n - 2)⌋`: take two primes `u < q ≤ s` close to `s`, a prime `p` close
  to `n - q ^ 2` and a prime `r` close to `n - u ^ 2`. The gap bound at the two offsets gives
  `⌊√(n - p)⌋ = q` and `⌊√(n - r)⌋ = u`, so `p ≠ r` and `a n ≥ 2`.

The interval certificates and the use of a prime gap bound twice follow the earlier work on this
sequence by anywheredoor, PanPapag and perturbedmuffin (reduction R2 of `conjecture_1` and notes).
-/

namespace OMA.R_OeisA237720_conjecture_2_R2

/-- A prime `p` with `q ^ 2 + p ≤ n ≤ q ^ 2 + p + 2 * q` has `⌊√(n - p)⌋ = q`. -/
theorem sqrt_eq {n q p : ℕ} (hL : q ^ 2 + p ≤ n) (hU : n ≤ q ^ 2 + p + 2 * q) :
    Nat.sqrt (n - p) = q := by
  have he : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
  exact (Nat.eq_sqrt'.mpr ⟨by omega, by omega⟩).symm

theorem two_le_a {n q p u r : ℕ} (hne : p ≠ r) (hq : q.Prime) (hp : p.Prime) (hu : u.Prime)
    (hr : r.Prime) (hpL : q ^ 2 + p ≤ n) (hpU : n ≤ q ^ 2 + p + 2 * q) (hpH : 2 * p ≤ n + 1)
    (hrL : u ^ 2 + r ≤ n) (hrU : n ≤ u ^ 2 + r + 2 * u) (hrH : 2 * r ≤ n + 1) :
    2 ≤ OeisA237720.a n := by
  have hsub : ({p, r} : Finset ℕ) ⊆ (Finset.Icc 1 ((n + 1) / 2)).filter
      (fun x : ℕ => x.Prime ∧ (Nat.sqrt (n - x)).Prime) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hx with rfl | rfl
    · exact ⟨⟨hp.one_lt.le, by omega⟩, hp, by rw [sqrt_eq hpL hpU]; exact hq⟩
    · exact ⟨⟨hr.one_lt.le, by omega⟩, hr, by rw [sqrt_eq hrL hrU]; exact hu⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  simpa [OeisA237720.a, Finset.sum_boole] using hc

/-- One application of a gap property at `n - q ^ 2`. -/
theorem second_prime
    (hP : ∀ x : ℕ, 2 ≤ x → x < 10 ^ 9 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3)
    {n q D : ℕ} (hlow : q ^ 2 + 2 ≤ n) (hD : n ≤ q ^ 2 + D) (hcap : n - q ^ 2 < 10 ^ 9)
    (hhalf : n ≤ 2 * q ^ 2 + 1) (hpow : D ^ 3 < (2 * q + 1) ^ 5) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 + p ≤ n ∧ n ≤ q ^ 2 + p + 2 * q ∧ 2 * p ≤ n + 1 := by
  obtain ⟨p, hp, hpx, hgap⟩ := hP (n - q ^ 2) (by omega) hcap
  have h1 : (n - q ^ 2) ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : n - q ^ 2 - p < 2 * q + 1 := lt_of_pow_lt_pow_left₀ 5 (by omega) (by omega)
  exact ⟨p, hp, by omega, by omega, by omega⟩

theorem offset {n s q G : ℕ} (hn : n ≤ (s + 1) ^ 2 + 1) (hqs : q ≤ s) (hg : s ≤ q + G) :
    n ≤ q ^ 2 + (G + 1) * (2 * s + 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqs
  have hd : d ≤ G := by omega
  have := Nat.mul_le_mul_right (2 * (q + d) + 2) (Nat.succ_le_succ hd)
  simp only [Nat.succ_eq_add_one] at this
  nlinarith

/-- Two primes `u < q` just below `s` give two different primes counted by `a n`. -/
theorem two_of_roots {n s q u G : ℕ}
    (hq : q.Prime) (hu : u.Prime) (huq : u < q) (hqs : q ≤ s) (hG : s ≤ u + G)
    (key : ∀ v : ℕ, v ≤ s → s ≤ v + G →
      ∃ p : ℕ, p.Prime ∧ v ^ 2 + p ≤ n ∧ n ≤ v ^ 2 + p + 2 * v ∧ 2 * p ≤ n + 1) :
    2 ≤ OeisA237720.a n := by
  obtain ⟨p, hp, hpL, hpU, hpH⟩ := key q hqs (by omega)
  obtain ⟨r, hr, hrL, hrU, hrH⟩ := key u (by omega) hG
  refine two_le_a ?_ hq hp hu hr hpL hpU hpH hrL hrU hrH
  rintro rfl
  have h1 := sqrt_eq hpL hpU
  have h2 := sqrt_eq hrL hrU
  omega

/-- The second prime when the offsets stay below `10 ^ 9`. -/
theorem power_key
    (hP : ∀ x : ℕ, 2 ≤ x → x < 10 ^ 9 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3)
    {n s G : ℕ} (hnL : s ^ 2 + 2 ≤ n) (hnU : n ≤ (s + 1) ^ 2 + 1)
    (hcap : (G + 1) * (2 * s + 2) < 10 ^ 9)
    (hhalf : (s + 1) ^ 2 ≤ 2 * (s - G) ^ 2)
    (hpow : ((G + 1) * (2 * s + 2)) ^ 3 < (2 * (s - G) + 1) ^ 5) :
    ∀ v : ℕ, v ≤ s → s ≤ v + G →
      ∃ p : ℕ, p.Prime ∧ v ^ 2 + p ≤ n ∧ n ≤ v ^ 2 + p + 2 * v ∧ 2 * p ≤ n + 1 := by
  intro v hvs hvG
  have h1 := Nat.pow_le_pow_left hvs 2
  have h2 : (s - G) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : (2 * (s - G) + 1) ^ 5 ≤ (2 * v + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h4 := offset hnU hvs hvG
  exact second_prime hP (by omega) h4 (by omega) (by omega) (by omega)

/-- Arithmetic of the three-fifths power bound from `s = 1500` on. -/
theorem power_arith {s g : ℕ} (hs : 1500 ≤ s) (hg : g ^ 5 ≤ s ^ 3) :
    18 * (g + 1) ≤ s ∧ (s + 1) ^ 2 ≤ 2 * (s - (2 * g + 1)) ^ 2 ∧
    ((2 * g + 1 + 1) * (2 * s + 2)) ^ 3 < (2 * (s - (2 * g + 1)) + 1) ^ 5 := by
  have hK : (40 * (g + 1)) ^ 5 ≤ 41 ^ 5 * s ^ 3 := by
    by_cases h40 : 40 ≤ g
    · calc (40 * (g + 1)) ^ 5 ≤ (41 * g) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ = 41 ^ 5 * g ^ 5 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hg
    · calc (40 * (g + 1)) ^ 5 ≤ 1600 ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ ≤ 41 ^ 5 * 1500 ^ 3 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3)
  have h18 : 18 * (g + 1) ≤ s := by
    have h2 : 1500 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
    have h3 : (40 * (18 * (g + 1))) ^ 5 ≤ (40 * s) ^ 5 := by
      calc (40 * (18 * (g + 1))) ^ 5 = 18 ^ 5 * (40 * (g + 1)) ^ 5 := by ring
        _ ≤ 18 ^ 5 * (41 ^ 5 * s ^ 3) := Nat.mul_le_mul_left _ hK
        _ = (18 ^ 5 * 41 ^ 5) * s ^ 3 := by ring
        _ ≤ (40 ^ 5 * s ^ 2) * s ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    rcases lt_or_ge (40 * s) (40 * (18 * (g + 1))) with h | h
    · exact absurd h3 (not_le.mpr (Nat.pow_lt_pow_left h (by decide)))
    · omega
  have h8 : 8 * (s + 1) ≤ 9 * (s - (2 * g + 1)) := by omega
  refine ⟨h18, ?_, ?_⟩
  · have := Nat.pow_le_pow_left h8 2
    nlinarith
  · generalize hW : 2 * (s - (2 * g + 1)) + 1 = W
    have hW16 : 16 * s ≤ 9 * W := by omega
    have h1 : 1500 * (s + 1) ≤ 1501 * s := by omega
    refine lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) ?_
    refine Nat.lt_of_mul_lt_mul_left (a := 40 ^ 15 * 1500 ^ 15 * 9 ^ 25) ?_
    have hspos : 0 < s ^ 24 := by positivity
    calc 40 ^ 15 * 1500 ^ 15 * 9 ^ 25 * (((2 * g + 1 + 1) * (2 * s + 2)) ^ 3) ^ 5
        = 4 ^ 15 * 9 ^ 25 * ((40 * (g + 1)) ^ 5) ^ 3 * (1500 * (s + 1)) ^ 15 := by ring
      _ ≤ 4 ^ 15 * 9 ^ 25 * (41 ^ 5 * s ^ 3) ^ 3 * (1501 * s) ^ 15 := by gcongr
      _ = (4 ^ 15 * 9 ^ 25 * 41 ^ 15 * 1501 ^ 15) * s ^ 24 := by ring
      _ < (40 ^ 15 * 1500 ^ 15 * 16 ^ 25 * 1500) * s ^ 24 :=
          Nat.mul_lt_mul_of_pos_right (by norm_num) hspos
      _ ≤ (40 ^ 15 * 1500 ^ 15 * 16 ^ 25 * s) * s ^ 24 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = 40 ^ 15 * 1500 ^ 15 * (16 * s) ^ 25 := by ring
      _ ≤ 40 ^ 15 * 1500 ^ 15 * (9 * W) ^ 25 := by gcongr
      _ = _ := by ring

/-- `a + b log y ≤ c y ^ k` for all `y ≥ y₀`, from its value and slope at `y₀`. -/
theorem log_le_pow {a b c y y₀ : ℝ} (k : ℕ) (h0 : 0 < y₀) (hy : y₀ ≤ y) (hc : 0 ≤ c)
    (hv : a + b * Real.log y₀ ≤ c * y₀ ^ k) (hsl : b ≤ c * y₀ ^ k * k) :
    a + b * Real.log y ≤ c * y ^ k := by
  have ht : 1 ≤ y / y₀ := (one_le_div h0).mpr hy
  have htp : 0 < y / y₀ := by linarith
  have hyt : y = y₀ * (y / y₀) := by field_simp
  have hlog : Real.log y = Real.log y₀ + Real.log (y / y₀) := by
    rw [← Real.log_mul h0.ne' htp.ne', ← hyt]
  have hl0 : 0 ≤ Real.log (y / y₀) := Real.log_nonneg ht
  have h1 : (k : ℝ) * Real.log (y / y₀) ≤ (y / y₀) ^ k - 1 := by
    rw [← Real.log_pow]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hcy : 0 ≤ c * y₀ ^ k := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hcy
  have h3 := mul_le_mul_of_nonneg_right hsl hl0
  have h4 : c * y ^ k = c * y₀ ^ k * (y / y₀) ^ k := by
    rw [mul_assoc, ← mul_pow, ← hyt]
  rw [h4, hlog]
  nlinarith

/-- If the offset is at most `4.01 y ^ (2 m)`, its gap bound is controlled by `log y`. -/
theorem sqrt_mul_log_le {x y : ℝ} (m : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x ≤ 4.01 * y ^ (2 * m)) :
    √x * Real.log x ≤ 2.003 * y ^ m * (1.39 + (2 * m : ℕ) * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have h1 : √x ≤ 2.003 * y ^ m := by
    rw [Real.sqrt_le_left (by positivity)]
    refine h.trans ?_
    rw [mul_pow, ← pow_mul, mul_comm m 2]
    gcongr
    norm_num
  have hl4 : Real.log 4.01 ≤ 1.39 := by
    have e : (4.01 : ℝ) = 2 ^ 2 * 1.0025 := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.0025 by norm_num)
    push_cast
    linarith
  have h2 : Real.log x ≤ 1.39 + (2 * m : ℕ) * Real.log y := by
    calc Real.log x ≤ Real.log (4.01 * y ^ (2 * m)) := Real.log_le_log (by linarith) h
      _ = Real.log 4.01 + (2 * m : ℕ) * Real.log y := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ _ := by linarith
  exact mul_le_mul h1 h2 (Real.log_nonneg hx) (by positivity)

/-- Roots `s` with gaps at most `√s`, where `s ≥ 390000`. -/
theorem real_mid {s g x : ℝ} (hs : 390000 ≤ s) (hg : g ^ 2 ≤ s) (hx : 1 ≤ x)
    (hxs : x ≤ (2 * g + 2) * (2 * s + 2)) :
    200 * (2 * g + 1) ≤ s ∧ √x * Real.log x ≤ 1.99 * s := by
  obtain ⟨y, hy0, hys⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ 4 = s :=
    ⟨√√s, by positivity, by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]⟩
  have hy : 24.9 ≤ y := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) hy0 ?_
    rw [hys]
    norm_num
    linarith
  have hgy : g ≤ y ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
    rw [← pow_mul, hys]
    exact hg
  have hy2 : 620 ≤ y ^ 2 := by nlinarith
  have hs2 : s = y ^ 2 * y ^ 2 := by rw [← hys]; ring
  refine ⟨by nlinarith, ?_⟩
  have h1 : x ≤ 4.01 * y ^ (2 * 3) := by
    have h3 : x ≤ (2 * y ^ 2 + 2) * (2 * s + 2) := hxs.trans (by gcongr)
    have h4 : y ^ (2 * 3) = y ^ 2 * s := by rw [← hys]; ring
    rw [h4]
    nlinarith
  refine (sqrt_mul_log_le 3 hx (by linarith) h1).trans ?_
  have hlog : Real.log 24.9 ≤ 3.47 := by
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log 24.9 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have h2 := log_le_pow (a := 2.78417) (b := 12.018) (c := 1.99) (y := y) (y₀ := 24.9) 1
    (by norm_num) hy (by norm_num) (by norm_num; linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ y ^ 3 by positivity)
  rw [← hys]
  push_cast
  nlinarith

/-- Roots `s ≥ 10 ^ 9`, with gaps at most `√s log s`. -/
theorem real_tail {s g x : ℝ} (hs : 10 ^ 9 ≤ s) (hg0 : 0 ≤ g) (hg : g ≤ √s * Real.log s)
    (hx : 1 ≤ x) (hxs : x ≤ (2 * g + 2) * (2 * s + 2)) :
    200 * (2 * g + 1) ≤ s ∧ √x * Real.log x ≤ 1.99 * s := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨y, hy0, hys⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ 40 = s :=
    ⟨s ^ ((40 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hs0 (by decide)⟩
  have hy : 1.678 ≤ y := by
    refine le_of_pow_le_pow_left₀ (n := 40) (by decide) hy0 ?_
    rw [hys]
    refine le_trans ?_ hs
    norm_num
  have hlog : Real.log 1.678 ≤ 0.51987 := by
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log (1.678 ^ 4) ≤ Real.log (2 ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  have hsq : √s = y ^ 20 := by
    rw [← hys, show (40 : ℕ) = 20 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have hgy : g ≤ y ^ 26 := by
    have h2 := log_le_pow (a := 0) (b := 40) (c := 1) (y := y) (y₀ := 1.678) 6
      (by norm_num) hy (by norm_num) (by norm_num; linarith) (by norm_num)
    have h3 : Real.log s = 40 * Real.log y := by
      rw [← hys, Real.log_pow]
      norm_num
    calc g ≤ y ^ 20 * Real.log s := hsq ▸ hg
      _ ≤ y ^ 20 * y ^ 6 := by
          gcongr
          rw [h3]
          linarith
      _ = y ^ 26 := by ring
  have hy14 : 1400 ≤ y ^ 14 := by
    calc (1400 : ℝ) ≤ 1.678 ^ 14 := by norm_num
      _ ≤ _ := by gcongr
  have hy26 : 1000 ≤ y ^ 26 := by
    calc (1000 : ℝ) ≤ 1.678 ^ 26 := by norm_num
      _ ≤ _ := by gcongr
  have hsy : s = y ^ 14 * y ^ 26 := by rw [← hys]; ring
  refine ⟨by nlinarith, ?_⟩
  have h1 : x ≤ 4.01 * y ^ (2 * 33) := by
    have h3 : x ≤ (2 * y ^ 26 + 2) * (2 * s + 2) := hxs.trans (by gcongr)
    have h4 : y ^ (2 * 33) = y ^ 26 * s := by rw [← hys]; ring
    rw [h4]
    nlinarith
  refine (sqrt_mul_log_le 33 hx (by linarith) h1).trans ?_
  have h2 := log_le_pow (a := 2.78417) (b := 132.198) (c := 1.99) (y := y) (y₀ := 1.678) 7
    (by norm_num) hy (by norm_num) (by norm_num; linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ y ^ 33 by positivity)
  have h4 : y ^ 33 * (1.99 * y ^ 7) = 1.99 * s := by rw [← hys]; ring
  rw [h4] at h3
  push_cast
  nlinarith

/-- Locate `x` between two consecutive keys of a chain. -/
theorem chain_locate {α : Type} (k : α → ℕ) {R : α → α → Prop} {x N : ℕ} (hx : x < N) :
    ∀ (l : List α) (e : α), List.IsChain R (e :: l) → k e ≤ x →
      k ((e :: l).getLast (List.cons_ne_nil e l)) = N →
      ∃ b c : α, R b c ∧ k b ≤ x ∧ x < k c := by
  intro l
  induction l with
  | nil => intro e _ h1 h2; simp only [List.getLast_singleton] at h2; omega
  | cons c l ih =>
    intro e h h1 h2
    rw [List.isChain_cons_cons] at h
    by_cases hc : x < k c
    · exact ⟨e, c, h.1, h1, hc⟩
    · exact ih c h.2 (by omega) (by rwa [List.getLast_cons_cons] at h2)

theorem prime_of_coprime {p B M : ℕ} (hall : ∀ d : ℕ, d < B → d.Prime → d ∣ M) (h2 : 2 ≤ p)
    (hlt : p < B ^ 2) (hg : Nat.gcd p M = 1) : p.Prime := by
  by_contra hp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hp
  have hlt' : p.minFac < B := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  have := Nat.dvd_gcd (Nat.minFac_dvd p) (hall _ hlt' hq)
  rw [hg] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- A primality test below `320 ^ 2` that is fast in the kernel. The large number is the product of
the primes below `320`. -/
theorem prime_of_test {p : ℕ}
    (h : (p ∈ [2, 3, 5, 7, 11, 13, 17] ∨ (19 ≤ p ∧ p < 361 ∧ Nat.gcd p 510510 = 1) ∨
        (361 ≤ p ∧ p < 102400 ∧ Nat.gcd p (29819592777931214269172453467810429868925511217482600306406141434158090 *
        649284072552115273655351325572729034895302914551244424480473) = 1))) :
    p.Prime := by
  have hall : ∀ d : ℕ, d < 320 → d < 2 ∨ (∃ e : ℕ, e < 18 ∧ 2 ≤ e ∧ e < d ∧ e ∣ d) ∨
      d ∣ (29819592777931214269172453467810429868925511217482600306406141434158090 *
        649284072552115273655351325572729034895302914551244424480473) := by
    decide +kernel
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hs : ∀ q ∈ [2, 3, 5, 7, 11, 13, 17], Nat.Prime q := by decide +kernel
    exact hs p h
  · exact prime_of_coprime (B := 19) (by decide +kernel) (by omega) (by omega) h3
  · refine prime_of_coprime (B := 320) (fun d hd hdp => ?_) (by omega) (by omega) h3
    rcases hall d hd with h | ⟨e, -, he2, hed, hdvd⟩ | h
    · exact absurd hdp.two_le (by omega)
    · rcases (Nat.dvd_prime hdp).mp hdvd with h | h <;> omega
    · exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The gap property below `10 ^ 5`, from a chain of primes. -/
theorem gap_small {x : ℕ} (h2 : 2 ≤ x) (hx : x < 10 ^ 5) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3 := by
  have h : List.IsChain (fun a b : ℕ => (a ∈ [2, 3, 5, 7, 11, 13, 17] ∨ (19 ≤ a ∧ a < 361 ∧ Nat.gcd a 510510 = 1) ∨
        (361 ≤ a ∧ a < 102400 ∧ Nat.gcd a (29819592777931214269172453467810429868925511217482600306406141434158090 *
        649284072552115273655351325572729034895302914551244424480473) = 1)) ∧
      (b - 1 - a) ^ 5 ≤ a ^ 3) [
    2, 3, 5, 7, 11, 13, 17, 23, 29, 37, 43, 53, 61, 73, 83, 97, 113, 131, 149, 167, 181, 199,
    223, 241, 263, 283, 313, 337, 367, 401, 433, 467, 503, 541, 577, 619, 661, 709, 761, 811,
    863, 919, 977, 1039, 1103, 1163, 1231, 1303, 1373, 1447, 1523, 1601, 1669, 1753, 1831, 1913,
    2003, 2099, 2179, 2273, 2377, 2477, 2579, 2689, 2803, 2917, 3037, 3137, 3259, 3373, 3499,
    3631, 3767, 3907, 4049, 4177, 4297, 4447, 4597, 4751, 4909, 5059, 5209, 5351, 5521, 5693,
    5869, 6047, 6229, 6397, 6581, 6763, 6961, 7159, 7351, 7559, 7759, 7963, 8179, 8389, 8609,
    8839, 9067, 9293, 9533, 9769, 10009, 10259, 10513, 10771, 11027, 11287, 11551, 11821, 12097,
    12379, 12659, 12941, 13229, 13523, 13807, 14107, 14411, 14723, 15031, 15349, 15671, 15991,
    16319, 16651, 16993, 17333, 17683, 18013, 18371, 18731, 19087, 19457, 19819, 20183, 20563,
    20947, 21323, 21713, 22111, 22511, 22907, 23321, 23719, 24137, 24551, 24979, 25411, 25849,
    26293, 26737, 27191, 27647, 28109, 28573, 29033, 29501, 29959, 30431, 30911, 31397, 31891,
    32381, 32887, 33391, 33893, 34403, 34919, 35449, 35983, 36523, 37061, 37607, 38153, 38713,
    39251, 39821, 40387, 40961, 41543, 42131, 42727, 43321, 43913, 44519, 45131, 45751, 46351,
    46957, 47591, 48221, 48859, 49499, 50153, 50789, 51449, 52121, 52783, 53453, 54139, 54829,
    55511, 56209, 56911, 57601, 58313, 59029, 59753, 60457, 61169, 61909, 62659, 63409, 64157,
    64921, 65687, 66463, 67231, 67993, 68777, 69557, 70351, 71161, 71971, 72767, 73589, 74419,
    75253, 76091, 76919, 77773, 78623, 79481, 80347, 81223, 82073, 82939, 83833, 84731, 85627,
    86539, 87443, 88339, 89261, 90191, 91129, 92051, 93001, 93949, 94907, 95873, 96847, 97813,
    98779, 99767, 100747] := by
    decide +kernel
  obtain ⟨a, b, ⟨ha, hab⟩, hax, hxb⟩ := chain_locate id (x := x) (N := 100747)
    (by omega) _ _ h h2 (by decide +kernel)
  simp only [id] at hax hxb
  exact ⟨a, prime_of_test ha, hax, (Nat.pow_le_pow_left (by omega) 5).trans
    (hab.trans (Nat.pow_le_pow_left hax 3))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem root_gap_17 {x : ℕ} (h2 : 181 ≤ x) (hx : x ≤ 600) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 17 := by
  have h : List.IsChain (fun a b : ℕ => (a ∈ [2, 3, 5, 7, 11, 13, 17] ∨ (19 ≤ a ∧ a < 361 ∧ Nat.gcd a 510510 = 1) ∨
        (361 ≤ a ∧ a < 102400 ∧ Nat.gcd a (29819592777931214269172453467810429868925511217482600306406141434158090 *
        649284072552115273655351325572729034895302914551244424480473) = 1)) ∧
      b ≤ a + 18) [
    181, 199, 211, 229, 241, 257, 271, 283, 293, 311, 317, 331, 349, 367, 383, 401, 419, 433,
    449, 467, 479, 491, 509, 523, 541, 557, 571, 587, 601] := by
    decide +kernel
  obtain ⟨a, b, ⟨ha, hab⟩, hax, hxb⟩ := chain_locate id (x := x) (N := 601)
    (by omega) _ _ h h2 (by decide +kernel)
  simp only [id] at hax hxb
  exact ⟨a, prime_of_test ha, hax, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem root_gap_33 {x : ℕ} (h2 : 563 ≤ x) (hx : x ≤ 1500) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 33 := by
  have h : List.IsChain (fun a b : ℕ => (a ∈ [2, 3, 5, 7, 11, 13, 17] ∨ (19 ≤ a ∧ a < 361 ∧ Nat.gcd a 510510 = 1) ∨
        (361 ≤ a ∧ a < 102400 ∧ Nat.gcd a (29819592777931214269172453467810429868925511217482600306406141434158090 *
        649284072552115273655351325572729034895302914551244424480473) = 1)) ∧
      b ≤ a + 34) [
    563, 593, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069,
    1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439, 1471, 1499,
    1531] := by
    decide +kernel
  obtain ⟨a, b, ⟨ha, hab⟩, hax, hxb⟩ := chain_locate id (x := x) (N := 1531)
    (by omega) _ _ h h2 (by decide +kernel)
  simp only [id] at hax hxb
  exact ⟨a, prime_of_test ha, hax, by omega⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- Entries `(m, q, p, u, r)`: the two witnesses `(q, p)` and `(u, r)` serve every `n` from `m`
up to the next entry. -/
theorem two_small {n : ℕ} (h1 : 121 ≤ n) (hn : n < 40507) : 2 ≤ OeisA237720.a n := by
  have h : List.IsChain (fun e f : ℕ × ℕ × ℕ × ℕ × ℕ =>
      (∀ t ∈ [e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2],
        (t ∈ [2, 3, 5, 7, 11, 13, 17] ∨ (19 ≤ t ∧ t < 361 ∧ Nat.gcd t 510510 = 1) ∨
        (361 ≤ t ∧ t < 102400 ∧ Nat.gcd t (29819592777931214269172453467810429868925511217482600306406141434158090 *
        649284072552115273655351325572729034895302914551244424480473) = 1))) ∧
      e.2.2.1 ≠ e.2.2.2.2 ∧
      e.2.1 ^ 2 + e.2.2.1 ≤ e.1 ∧ f.1 ≤ e.2.1 ^ 2 + e.2.2.1 + 2 * e.2.1 + 1 ∧
      2 * e.2.2.1 ≤ e.1 + 1 ∧ e.2.2.2.1 ^ 2 + e.2.2.2.2 ≤ e.1 ∧
      f.1 ≤ e.2.2.2.1 ^ 2 + e.2.2.2.2 + 2 * e.2.2.2.1 + 1 ∧ 2 * e.2.2.2.2 ≤ e.1 + 1) [
    (121, 7, 61, 7, 59), (123, 11, 2, 7, 61), (125, 11, 3, 11, 2), (146, 11, 23, 11, 19),
    (163, 11, 41, 11, 37), (181, 13, 11, 13, 7), (203, 13, 31, 13, 29), (225, 13, 53, 11, 103),
    (247, 13, 73, 13, 71), (267, 13, 97, 13, 89), (285, 13, 113, 13, 109), (305, 17, 13, 17, 11),
    (335, 17, 43, 17, 41), (365, 19, 3, 19, 2), (402, 19, 41, 19, 37), (437, 19, 73, 19, 71),
    (471, 19, 109, 19, 107), (507, 19, 139, 19, 137), (537, 23, 7, 23, 5), (581, 23, 47, 23, 43),
    (619, 23, 89, 23, 83), (659, 23, 127, 19, 293), (693, 23, 163, 23, 157),
    (733, 23, 199, 23, 197), (773, 23, 241, 23, 239), (815, 23, 283, 23, 281),
    (857, 29, 13, 29, 11), (911, 29, 67, 29, 61), (961, 29, 113, 29, 109),
    (1009, 31, 47, 31, 43), (1067, 31, 103, 31, 101), (1125, 31, 163, 29, 283),
    (1183, 29, 337, 31, 211), (1235, 31, 271, 31, 269), (1293, 31, 331, 29, 449),
    (1349, 31, 383, 31, 379), (1403, 37, 31, 37, 29), (1473, 37, 103, 37, 101),
    (1545, 37, 173, 37, 167), (1611, 37, 241, 37, 239), (1683, 41, 2, 37, 313),
    (1757, 41, 73, 41, 71), (1835, 41, 151, 41, 149), (1913, 43, 61, 43, 59),
    (1995, 41, 313, 43, 139), (2075, 43, 223, 41, 389), (2153, 41, 467, 43, 293),
    (2229, 47, 19, 47, 17), (2321, 47, 109, 47, 107), (2411, 47, 199, 47, 197),
    (2501, 47, 283, 47, 281), (2585, 47, 373, 47, 367), (2671, 47, 461, 47, 457),
    (2761, 47, 547, 43, 911), (2847, 53, 37, 53, 31), (2947, 53, 137, 53, 131),
    (3047, 53, 233, 53, 229), (3145, 53, 331, 53, 317), (3233, 53, 421, 53, 419),
    (3335, 53, 523, 53, 521), (3437, 53, 619, 53, 617), (3533, 59, 47, 59, 43),
    (3643, 59, 157, 59, 151), (3751, 61, 29, 59, 269), (3869, 61, 139, 59, 383),
    (3983, 61, 257, 59, 499), (4099, 61, 373, 59, 617), (4217, 61, 491, 59, 733),
    (4333, 61, 607, 61, 601), (4445, 61, 719, 61, 709), (4553, 67, 61, 67, 59),
    (4683, 67, 193, 67, 191), (4815, 67, 317, 67, 313), (4937, 67, 443, 67, 439),
    (5063, 71, 19, 71, 17), (5201, 71, 157, 71, 151), (5335, 73, 5, 73, 3),
    (5479, 73, 149, 71, 433), (5617, 73, 283, 73, 281), (5757, 73, 421, 73, 419),
    (5895, 73, 563, 71, 853), (6037, 73, 701, 71, 991), (6175, 73, 839, 71, 1129),
    (6313, 79, 71, 79, 67), (6467, 79, 223, 79, 211), (6611, 79, 367, 79, 359),
    (6759, 79, 509, 73, 1429), (6905, 83, 13, 83, 11), (7067, 83, 173, 83, 167),
    (7223, 83, 331, 79, 977), (7377, 83, 487, 83, 479), (7535, 83, 643, 83, 641),
    (7697, 83, 797, 79, 1453), (7853, 83, 953, 79, 1609), (8009, 89, 83, 89, 79),
    (8179, 89, 257, 89, 251), (8351, 89, 421, 89, 419), (8519, 89, 593, 89, 587),
    (8687, 89, 761, 89, 757), (8857, 89, 929, 89, 919), (9019, 89, 1097, 89, 1093),
    (9193, 89, 1259, 83, 2297), (9353, 89, 1429, 89, 1427), (9527, 97, 113, 97, 109),
    (9713, 97, 293, 89, 1789), (9889, 97, 479, 97, 467), (10071, 97, 661, 97, 659),
    (10263, 101, 61, 101, 59), (10463, 101, 257, 101, 251), (10655, 103, 43, 103, 41),
    (10857, 103, 241, 101, 653), (11057, 103, 443, 101, 853), (11257, 103, 647, 103, 643),
    (11459, 107, 7, 107, 5), (11669, 107, 211, 103, 1051), (11867, 107, 409, 101, 1663),
    (12067, 109, 181, 107, 617), (12281, 109, 397, 107, 829), (12493, 109, 607, 107, 1039),
    (12703, 109, 821, 107, 1249), (12913, 113, 139, 113, 137), (13133, 113, 359, 113, 353),
    (13349, 113, 577, 113, 571), (13567, 113, 797, 113, 787), (13783, 113, 1013, 113, 1009),
    (14005, 113, 1231, 113, 1229), (14225, 113, 1453, 113, 1451), (14447, 113, 1669, 113, 1667),
    (14663, 113, 1889, 109, 2777), (14877, 113, 2099, 113, 2089), (15085, 113, 2311, 113, 2309),
    (15305, 113, 2531, 113, 2521), (15517, 113, 2741, 109, 3631), (15731, 113, 2957, 113, 2953),
    (15949, 113, 3169, 113, 3167), (16163, 127, 31, 127, 29), (16413, 127, 283, 127, 281),
    (16665, 127, 523, 127, 521), (16905, 127, 773, 127, 769), (17153, 127, 1021, 127, 1019),
    (17403, 131, 241, 131, 239), (17663, 131, 499, 131, 491), (17915, 131, 751, 131, 743),
    (18167, 131, 997, 131, 991), (18415, 131, 1249, 127, 2281), (18665, 131, 1499, 131, 1493),
    (18917, 137, 139, 137, 137), (19181, 137, 409, 137, 401), (19445, 137, 673, 139, 113),
    (19713, 139, 389, 137, 941), (19985, 139, 661, 139, 659), (20259, 139, 937, 137, 1489),
    (20533, 137, 1759, 139, 1201), (20801, 137, 2029, 139, 1471), (21071, 139, 1747, 139, 1741),
    (21341, 139, 2017, 139, 2011), (21611, 139, 2287, 139, 2281), (21881, 139, 2557, 137, 3109),
    (22153, 139, 2819, 137, 3373), (22417, 149, 211, 149, 199), (22699, 149, 491, 149, 487),
    (22987, 151, 181, 151, 179), (23283, 151, 479, 151, 467), (23571, 151, 769, 149, 1367),
    (23867, 151, 1063, 151, 1061), (24165, 151, 1361, 149, 1951), (24451, 149, 2243, 151, 1637),
    (24741, 157, 89, 157, 83), (25047, 157, 397, 157, 389), (25353, 157, 701, 157, 691),
    (25655, 157, 997, 157, 991), (25955, 157, 1303, 157, 1301), (26265, 157, 1613, 157, 1609),
    (26573, 163, 3, 163, 2), (26898, 163, 317, 163, 313), (27209, 163, 631, 157, 2557),
    (27521, 163, 947, 163, 941), (27837, 163, 1259, 157, 3187), (28151, 167, 257, 167, 251),
    (28475, 167, 577, 163, 1901), (28797, 167, 907, 163, 2221), (29117, 167, 1223, 167, 1217),
    (29441, 167, 1549, 167, 1543), (29767, 167, 1877, 167, 1873), (30097, 173, 167, 173, 163),
    (30439, 173, 509, 173, 503), (30779, 173, 839, 167, 2887), (31111, 173, 1181, 173, 1171),
    (31447, 173, 1511, 167, 3557), (31781, 173, 1847, 167, 3889), (32113, 179, 71, 179, 67),
    (32467, 179, 421, 179, 419), (32819, 181, 53, 179, 773), (33173, 181, 409, 179, 1129),
    (33529, 179, 1487, 181, 761), (33885, 181, 1123, 181, 1117), (34241, 181, 1471, 181, 1459),
    (34583, 179, 2539, 181, 1811), (34935, 179, 2887, 181, 2161), (35285, 181, 2521, 179, 3229),
    (35629, 181, 2861, 179, 3583), (35983, 181, 3221, 181, 3217), (36341, 179, 4297, 181, 3571),
    (36695, 191, 211, 191, 199), (37063, 191, 577, 191, 571), (37435, 193, 181, 191, 953),
    (37817, 193, 563, 193, 557), (38193, 193, 941, 193, 937), (38573, 193, 1321, 193, 1319),
    (38955, 197, 139, 197, 137), (39341, 197, 523, 197, 521), (39725, 197, 911, 199, 113),
    (40113, 199, 509, 197, 1303), (40507, 0, 0, 0, 0)] := by
    decide +kernel
  obtain ⟨⟨m, q, p, u, r⟩, f, ⟨ht, c1, c6, c7, c8, c9, c10, c11⟩, hl, hr⟩ :=
    chain_locate Prod.fst hn _ _ h h1 (by decide +kernel)
  dsimp only at *
  exact two_le_a c1 (prime_of_test (ht q (by simp))) (prime_of_test (ht p (by simp)))
    (prime_of_test (ht u (by simp))) (prime_of_test (ht r (by simp)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Middle range of `s`, with a constant bound `g` for the gaps below `s`. -/
theorem two_mid
    (hP : ∀ x : ℕ, 2 ≤ x → x < 10 ^ 9 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3)
    {n s : ℕ} (hs : 200 ≤ s) (hs' : s ≤ 1500) (hnL : s ^ 2 + 2 ≤ n)
    (hnU : n ≤ (s + 1) ^ 2 + 1) : 2 ≤ OeisA237720.a n := by
  by_cases h6 : s ≤ 600
  · obtain ⟨q, hq, hqs, hqg⟩ := root_gap_17 (x := s) (by omega) h6
    obtain ⟨u, hu, huq, hug⟩ := root_gap_17 (x := q - 1) (by omega) (by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    refine two_of_roots hq hu (by omega) hqs (by omega) (power_key hP (G := 35) hnL hnU (by omega) ?_ ?_)
    · rw [show 200 + t - 35 = 165 + t by omega]; nlinarith
    · rw [show 200 + t - 35 = 165 + t by omega]
      ring_nf
      nlinarith [sq_nonneg t, Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5)]
  · obtain ⟨q, hq, hqs, hqg⟩ := root_gap_33 (x := s) (by omega) hs'
    obtain ⟨u, hu, huq, hug⟩ := root_gap_33 (x := q - 1) (by omega) (by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 600 ≤ s by omega)
    refine two_of_roots hq hu (by omega) hqs (by omega) (power_key hP (G := 67) hnL hnU (by omega) ?_ ?_)
    · rw [show 600 + t - 67 = 533 + t by omega]; nlinarith
    · rw [show 600 + t - 67 = 533 + t by omega]
      ring_nf
      nlinarith [sq_nonneg t, Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5)]

/-- The finite part of the classification. -/
theorem small_cases : ∀ n : ℕ, n < 121 →
    (OeisA237720.a n = 1 ↔ n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120)) := by
  decide +kernel

/-- Bounded range, a finite check: for `10 ^ 5 ≤ x < 10 ^ 9` there is a prime `p ≤ x` at distance
at most `√x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 10 ^ 5 ≤ x → x < 10 ^ 9 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 2 ≤ x

/-- Unbounded range: for `x ≥ 10 ^ 9` there is a prime `p ≤ x` at distance at most
`√x * log x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 10 ^ 9 ≤ x → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ ((x - p : ℕ) : ℝ) ≤ √(x : ℝ) * Real.log x

/-- The second prime when the offsets may exceed `10 ^ 9`. -/
theorem log_key (h2 : H2)
    (hP : ∀ x : ℕ, 2 ≤ x → x < 10 ^ 9 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3)
    {n s g : ℕ} (hs : 390000 ≤ s) (hnL : s ^ 2 + 2 ≤ n) (hnU : n ≤ (s + 1) ^ 2 + 1)
    (hg : ∀ x : ℝ, 1 ≤ x → x ≤ (2 * (g : ℝ) + 2) * (2 * s + 2) →
      200 * (2 * (g : ℝ) + 1) ≤ s ∧ √x * Real.log x ≤ 1.99 * s)
    (hsmall : ∀ v : ℕ, v ≤ s → s ≤ v + (2 * g + 1) → n - v ^ 2 < 10 ^ 9 →
      (n - v ^ 2) ^ 3 < (2 * v + 1) ^ 5) :
    ∀ v : ℕ, v ≤ s → s ≤ v + (2 * g + 1) →
      ∃ p : ℕ, p.Prime ∧ v ^ 2 + p ≤ n ∧ n ≤ v ^ 2 + p + 2 * v ∧ 2 * p ≤ n + 1 := by
  intro v hvs hvG
  have hGs : 200 * (2 * g + 1) ≤ s := by
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have := (hg 1 le_rfl (by nlinarith)).1
    exact_mod_cast this
  have hv200 : 199 * s ≤ 200 * v := by omega
  have h1 := Nat.pow_le_pow_left hvs 2
  have h3 := Nat.pow_le_pow_left hv200 2
  have hhalf : n ≤ 2 * v ^ 2 + 1 := by nlinarith
  have hoff := offset hnU hvs hvG
  by_cases hc : n - v ^ 2 < 10 ^ 9
  · exact second_prime hP (D := n - v ^ 2) (by omega) (by omega) hc hhalf (hsmall v hvs hvG hc)
  · obtain ⟨p, hp, hpx, hgap⟩ := h2 (n - v ^ 2) (by omega)
    have hD : ((n - v ^ 2 : ℕ) : ℝ) ≤ (2 * (g : ℝ) + 2) * (2 * s + 2) := by
      have h4 : n - v ^ 2 ≤ (2 * g + 2) * (2 * s + 2) := by
        rw [show 2 * g + 2 = 2 * g + 1 + 1 by ring]
        omega
      exact_mod_cast h4
    have hone : (1 : ℝ) ≤ ((n - v ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ n - v ^ 2 := by omega
      exact_mod_cast this
    have hle := hgap.trans (hg _ hone hD).2
    have h5 : 100 * (n - v ^ 2 - p) ≤ 199 * s := by
      have : (100 : ℝ) * ((n - v ^ 2 - p : ℕ) : ℝ) ≤ 199 * s := by linarith
      exact_mod_cast this
    exact ⟨p, hp, by omega, by omega, by omega⟩

theorem sq_to_pow {g s : ℕ} (hs : 0 < s) (hg : g ^ 2 ≤ s) : g ^ 5 ≤ s ^ 3 := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _) ?_
  calc (g ^ 5) ^ 2 = (g ^ 2) ^ 5 := by ring
    _ ≤ s ^ 5 := Nat.pow_le_pow_left hg 5
    _ ≤ s ^ 6 := Nat.pow_le_pow_right hs (by decide)
    _ = _ := by ring

theorem max_gap {a b B k : ℕ} (ha : a ^ k ≤ B) (hb : b ^ k ≤ B) :
    ∃ g : ℕ, g ^ k ≤ B ∧ a ≤ g ∧ b ≤ g := by
  rcases le_total a b with h | h
  · exact ⟨b, hb, h, le_rfl⟩
  · exact ⟨a, ha, le_rfl, h⟩

theorem main : H1 → H2 → type_of% @OeisA237720.conjecture_2 := by
  intro h1 h2 n
  have hP : ∀ x : ℕ, 2 ≤ x → x < 10 ^ 9 →
      ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3 := by
    intro x hx hx9
    by_cases ha : x < 10 ^ 5
    · exact gap_small hx ha
    · obtain ⟨p, hp, hpx, hg⟩ := h1 x (by omega) hx9
      exact ⟨p, hp, hpx, sq_to_pow (by omega) hg⟩
  by_cases hn : n < 121
  · exact small_cases n hn
  suffices htwo : 2 ≤ OeisA237720.a n by
    constructor
    · intro h; omega
    · intro h; omega
  by_cases hc : n < 40507
  · exact two_small (by omega) hc
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (n - 2) := ⟨_, rfl⟩
  have hlo : s ^ 2 ≤ n - 2 := Nat.le_sqrt'.mp hs.le
  have hhi : n - 2 < (s + 1) ^ 2 := Nat.sqrt_lt'.mp (by omega)
  have h200 : 200 ≤ s := hs ▸ Nat.le_sqrt'.mpr (by omega)
  have hnL : s ^ 2 + 2 ≤ n := by omega
  have hnU : n ≤ (s + 1) ^ 2 + 1 := by omega
  clear hs hlo hhi
  by_cases hm : s ≤ 1500
  · exact two_mid hP h200 hm hnL hnU
  by_cases h15 : s < 150000
  · -- `s < 150000`: three-fifths power gaps, offsets below `10 ^ 9`
    obtain ⟨q, hq, hqs, hqg⟩ := hP s (by omega) (by omega)
    have hq18 := (power_arith (by omega) hqg).1
    obtain ⟨u, hu, huq, hug⟩ := hP (q - 1) (by omega) (by omega)
    have hug' : (q - 1 - u) ^ 5 ≤ s ^ 3 := hug.trans (Nat.pow_le_pow_left (by omega) 3)
    obtain ⟨g, hg, hg1, hg2⟩ := max_gap hqg hug'
    have hg3 : g < 1276 := by
      refine lt_of_pow_lt_pow_left₀ 5 (by decide) (hg.trans_lt ?_)
      exact (Nat.pow_lt_pow_left h15 (by decide)).trans (by norm_num)
    have hcap : (2 * g + 1 + 1) * (2 * s + 2) < 10 ^ 9 :=
      (Nat.mul_le_mul (show 2 * g + 1 + 1 ≤ 2552 by omega)
        (show 2 * s + 2 ≤ 300000 by omega)).trans_lt (by norm_num)
    obtain ⟨-, ha, hb⟩ := power_arith (by omega) hg
    exact two_of_roots hq hu (by omega) hqs (by omega) (power_key hP hnL hnU hcap ha hb)
  by_cases h9 : s < 10 ^ 9
  · -- `s < 10 ^ 9`: gaps at most `√s`
    obtain ⟨q, hq, hqs, hqg⟩ := h1 s (by omega) h9
    have hq5 : s - q < 50000 :=
      lt_of_pow_lt_pow_left₀ 2 (by decide) (hqg.trans_lt (h9.trans (by norm_num)))
    obtain ⟨u, hu, huq, hug⟩ := h1 (q - 1) (by omega) (by omega)
    have hqg' : (s - q) ^ 2 ≤ s ^ 1 := by rwa [pow_one]
    have hug' : (q - 1 - u) ^ 2 ≤ s ^ 1 := by rw [pow_one]; omega
    obtain ⟨g, hg, hg1, hg2⟩ := max_gap hqg' hug'
    rw [pow_one] at hg
    obtain ⟨-, ha, hb⟩ := power_arith (by omega) (sq_to_pow (by omega) hg)
    by_cases h39 : s < 390000
    · have hg3 : g < 625 :=
        lt_of_pow_lt_pow_left₀ 2 (by decide) (hg.trans_lt (h39.trans (by norm_num)))
      have hcap : (2 * g + 1 + 1) * (2 * s + 2) < 10 ^ 9 :=
        (Nat.mul_le_mul (show 2 * g + 1 + 1 ≤ 1250 by omega)
          (show 2 * s + 2 ≤ 780000 by omega)).trans_lt (by norm_num)
      exact two_of_roots hq hu (by omega) hqs (by omega) (power_key hP hnL hnU hcap ha hb)
    · refine two_of_roots hq hu (by omega) hqs (G := 2 * g + 1) (by omega)
        (log_key h2 hP (by omega) hnL hnU ?_ ?_)
      · intro x hx hxs
        exact real_mid (by exact_mod_cast not_lt.mp h39)
          (by exact_mod_cast hg) hx hxs
      · intro v hvs hvG _
        have h4 := offset hnU hvs hvG
        exact (Nat.pow_le_pow_left (by omega) 3).trans_lt
          (hb.trans_le (Nat.pow_le_pow_left (by omega) 5))
  · -- `s ≥ 10 ^ 9`: gaps at most `√s log s`
    have hs9 : (10 : ℝ) ^ 9 ≤ s := by exact_mod_cast not_lt.mp h9
    obtain ⟨q, hq, hqs, hqg⟩ := h2 s (by omega)
    have hq200 : 200 * (2 * (s - q) + 1) ≤ s := by
      have := (real_tail hs9 (Nat.cast_nonneg (s - q)) hqg le_rfl (by
        nlinarith [Nat.cast_nonneg (α := ℝ) (s - q)])).1
      exact_mod_cast this
    have hug : ∃ u : ℕ, u.Prime ∧ u ≤ q - 1 ∧
        ((q - 1 - u : ℕ) : ℝ) ≤ √(s : ℝ) * Real.log s := by
      have hcast : ((q - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast (show q - 1 ≤ s by omega)
      have hlog1 : 1 ≤ Real.log s := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        linarith
      by_cases hc9 : q - 1 < 10 ^ 9
      · obtain ⟨u, hu, huq, hug⟩ := h1 (q - 1) (by omega) hc9
        refine ⟨u, hu, huq, ?_⟩
        have h5 : ((q - 1 - u : ℕ) : ℝ) ≤ √(s : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          exact_mod_cast hug.trans (show q - 1 ≤ s by omega)
        nlinarith [Real.sqrt_nonneg (s : ℝ)]
      · obtain ⟨u, hu, huq, hug⟩ := h2 (q - 1) (by omega)
        refine ⟨u, hu, huq, hug.trans ?_⟩
        have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < q - 1 by omega)
        have hone : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ q - 1 by omega)
        exact mul_le_mul (Real.sqrt_le_sqrt hcast) (Real.log_le_log hpos hcast)
          (Real.log_nonneg hone) (Real.sqrt_nonneg _)
    obtain ⟨u, hu, huq, hug⟩ := hug
    obtain ⟨g, hg, hg1, hg2⟩ : ∃ g : ℕ, (g : ℝ) ≤ √(s : ℝ) * Real.log s ∧
        s - q ≤ g ∧ q - 1 - u ≤ g := by
      rcases le_total (s - q) (q - 1 - u) with h | h
      · exact ⟨_, hug, h, le_rfl⟩
      · exact ⟨_, hqg, le_rfl, h⟩
    have hreal := fun (x : ℝ) hx hxs => real_tail (x := x) hs9 (Nat.cast_nonneg g) hg hx hxs
    refine two_of_roots hq hu (by omega) hqs (G := 2 * g + 1) (by omega)
      (log_key h2 hP (by omega) hnL hnU hreal ?_)
    intro v hvs hvG hc9
    have hGs : 200 * (2 * g + 1) ≤ s := by
      have := (hreal 1 le_rfl (by nlinarith [Nat.cast_nonneg (α := ℝ) g])).1
      exact_mod_cast this
    calc (n - v ^ 2) ^ 3 < (10 ^ 9) ^ 3 := Nat.pow_lt_pow_left hc9 (by decide)
      _ ≤ (10 ^ 9) ^ 5 := by norm_num
      _ ≤ (2 * v + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5

end OMA.R_OeisA237720_conjecture_2_R2
