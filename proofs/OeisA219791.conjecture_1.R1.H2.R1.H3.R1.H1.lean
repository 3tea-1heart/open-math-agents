import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1

-- Step OeisA219791.conjecture_1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction OeisA219791.conjecture_1.R1.H2.R1.H3.R1
-- Credit: @yidakra
-- H1 := ∀ m : ℕ, 5000000 ≤ m → m ≤ 5000300 → ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1)

namespace OMA.A219791g
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 10010896. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 3163 n || g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact G h1 h
def pw (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | f + 1, a, e => if e = 0 then 1 % p else pw p f (a ^ 256 % p) (e / 256) * a ^ (e % 256) % p

lemma W (p : ℕ) : ∀ f a e, e < 256 ^ f → pw p f a e = a ^ e % p
  | 0, a, e, h => by simp [pw, show e = 0 by simpa using h]
  | f + 1, a, e, h => by
    rw [pw]
    split_ifs with he
    · simp [he]
    · rw [W p f _ _ (by rw [pow_succ] at h; omega), ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
        Nat.div_add_mod]

lemma W' (p a e : ℕ) : pw p e a e = a ^ e % p := W p e a e (Nat.lt_pow_self (by norm_num))

lemma D {p r q w a : ℕ} (hr : r.Prime) (hrp : r ∣ p) (hq : q.Prime) (hw : 0 < w) (hQ : q ^ w ∣ p - 1)
    (h1 : a ^ (p - 1) % p = 1) (h2 : Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1) : q ^ w ∣ r - 1 := by
  haveI := Fact.mk hr; haveI := Fact.mk hq
  have c : ∀ x, ((x % p : ℕ) : ZMod r) = x := fun x => by
    rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hrp, ZMod.natCast_mod]
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have e1 : (p - 1) / q = q ^ v * m := by
    rw [hm, pow_succ, mul_right_comm, Nat.mul_div_cancel _ hq.pos]
  have y1 : ((a : ZMod r) ^ m) ^ q ^ (v + 1) = 1 := by
    rw [← pow_mul, mul_comm, ← hm, ← Nat.cast_pow, ← c, h1, Nat.cast_one]
  have y2 : ¬ ((a : ZMod r) ^ m) ^ q ^ v = 1 := by
    rw [← pow_mul, mul_comm, ← e1, ← Nat.cast_pow, ← c]
    intro h
    have h0 : 0 < a ^ ((p - 1) / q) % p := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have : r ∣ a ^ ((p - 1) / q) % p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h0, h]; simp
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h2 this hrp)
  rw [← orderOf_eq_prime_pow y2 y1]
  exact ZMod.orderOf_dvd_card_sub_one fun h => by
    rw [h, zero_pow (pow_pos hq.pos _).ne'] at y1; exact zero_ne_one y1

/-- Pocklington with one prime `s`: here `N - 1 = (j * s) ^ 2` and `j < s`, so a prime factor of
`N` that is `1` modulo `s ^ 2` is larger than the square root of `N`. -/
lemma PK {N j s : ℕ} (hs : s.Prime) (hjs : j < s) (hN : N = (j * s) ^ 2 + 1)
    (h1 : 2 ^ (N - 1) % N = 1) (h2 : Nat.gcd (2 ^ ((N - 1) / s) % N - 1) N = 1) : N.Prime := by
  by_contra hp
  have hN2 : N ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have hr := Nat.minFac_prime hN2
  have hd : s ^ 2 ∣ N.minFac - 1 :=
    D hr (Nat.minFac_dvd N) hs (by norm_num)
      (by rw [hN, Nat.add_sub_cancel, mul_pow]; exact Dvd.intro_left _ rfl) h1 h2
  have h3 := Nat.le_of_dvd (by have := hr.two_le; omega) hd
  have h4 := Nat.minFac_sq_le_self (by omega) hp
  have a1 : j * s < s * s := Nat.mul_lt_mul_of_pos_right hjs hs.pos
  have a2 : (j * s) ^ 2 < (s * s) ^ 2 := Nat.pow_lt_pow_left a1 (by norm_num)
  have a3 : s * s < N.minFac := by
    have := hr.two_le
    rw [sq] at h3
    omega
  have a4 : (s * s) ^ 2 < N.minFac ^ 2 := Nat.pow_lt_pow_left a3 (by norm_num)
  omega
/-- The number to certify, for `d = m - j`. -/
def Nv (m j : ℕ) : ℕ := (m * (m + 1) - (m - j) * (m - j + 1)) ^ 2 + 1
/-- Witness test for `d = m - j`: with `s = 2 * m + 1 - j` prime and `j < s`, the number is
`(j * s) ^ 2 + 1` and base 2 passes the Pocklington test for the prime `s`. -/
def w (m j : ℕ) : Bool :=
  Nat.blt 0 j && Nat.ble j m && pb (2 * m + 1 - j) && Nat.blt j (2 * m + 1 - j) &&
    Nat.beq (m * (m + 1) - (m - j) * (m - j + 1)) (j * (2 * m + 1 - j)) &&
    Nat.beq (pw (Nv m j) (Nv m j - 1) 2 (Nv m j - 1)) 1 &&
    Nat.beq (Nat.gcd (pw (Nv m j) ((Nv m j - 1) / (2 * m + 1 - j)) 2
      ((Nv m j - 1) / (2 * m + 1 - j)) - 1) (Nv m j)) 1
lemma Wm {m j : ℕ} (h : w m j = true) :
    ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1) := by
  simp only [w, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, W'] at h
  obtain ⟨⟨⟨⟨⟨⟨hj0, hjm⟩, hs⟩, hjs⟩, hv⟩, h1⟩, h2⟩ := h
  exact ⟨m - j, by omega, PK (N := Nv m j) (L hs) hjs (by rw [Nv, hv]) h1 h2⟩
/-- The value of `j` for `m = 5000000 + i`. -/
def Jl : List ℕ := [118, 120, 604, 786, 72, 40, 130, 44, 46, 280, 90, 80, 544, 120, 1252, 270, 60, 98, 276, 102, 140, 304, 138, 286, 30, 1250, 34, 36, 150, 170, 790, 120, 92, 96, 600, 170, 334, 56, 316, 150, 180, 334, 622, 606, 670, 190, 120, 16, 190, 80, 110, 174, 162, 116, 772, 210, 650, 682, 210, 190, 178, 104, 154, 1150, 192, 268, 1390, 144, 16, 802, 38, 1094, 4, 26, 260, 30, 14, 52, 226, 230, 1748, 24, 866, 656, 532, 30, 284, 96, 56, 520, 208, 300, 248, 280, 1470, 1568, 174, 456, 226, 10, 488, 100, 546, 270, 40, 70, 330, 284, 580, 30, 118, 84, 558, 560, 60, 110, 64, 94, 266, 490, 378, 650, 22, 316, 230, 280, 280, 152, 356, 180, 8, 244, 376, 6, 250, 10, 450, 28, 16, 350, 568, 394, 62, 380, 150, 318, 320, 34, 36, 362, 48, 80, 34, 60, 1092, 338, 124, 194, 346, 412, 60, 304, 102, 66, 190, 228, 110, 146, 826, 680, 88, 40, 354, 1000, 180, 128, 4, 52, 756, 280, 108, 134, 118, 970, 350, 718, 10, 18, 106, 30, 18, 364, 46, 416, 2462, 1158, 254, 256, 126, 50, 38, 174, 134, 506, 52, 140, 590, 192, 146, 40, 118, 60, 406, 496, 792, 178, 94, 96, 80, 210, 338, 274, 276, 90, 92, 858, 150, 194, 6, 230, 488, 240, 236, 800, 12, 218, 110, 136, 206, 310, 28, 770, 182, 1006, 110, 10, 550, 56, 236, 270, 528, 400, 54, 516, 52, 58, 134, 586, 1170, 62, 40, 384, 176, 16, 640, 80, 80, 82, 566, 82, 568, 1460, 64, 576, 210, 188, 204, 74, 106, 1090, 660, 224, 54, 306, 400, 628, 1524, 38, 96, 942, 358, 204, 2, 136, 150, 288, 364, 84, 336, 250, 148]
/-- Row test. -/
def r (m : ℕ) : Bool := w m (Jl.getD (m - 5000000) 0)

lemma T0 : ((List.range 301).all fun k => r (5000000 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 5000000 ≤ n) (h2 : n < 5000301) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  exact key _ _ T0 (by omega) (by omega)

end OMA.A219791g

open OMA.A219791g in
theorem OMA.solution : OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1.H1 := by
  intro m h1 h2
  exact Wm (T m (by omega) (by omega))
