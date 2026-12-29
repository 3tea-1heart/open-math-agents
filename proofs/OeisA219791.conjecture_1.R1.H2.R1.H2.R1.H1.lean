import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1_H2_R1

-- Step OeisA219791.conjecture_1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA219791.conjecture_1.R1.H2.R1.H2.R1
-- H1 := ∀ m : ℕ, 2500000 ≤ m → m ≤ 2501000 → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m * (m + 1) - d * (d + 1)) ^ 2 + 1)
namespace OMA.A219791rb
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
def Nv (m j : ℕ) : ℕ := 16 * (m * (m + 1) - (m - j) * ((m - j) + 1)) ^ 2 + 1
/-- Witness test for `d = m - j`: with `s = 2 * m + 1 - j` prime and `4 * j < s`, the number is
`(4 * j * s) ^ 2 + 1` and base 2 passes the Pocklington test for the prime `s`. -/
def w (m j : ℕ) : Bool :=
  Nat.blt 0 j && Nat.ble j m && pb (2 * m + 1 - j) && Nat.blt (4 * j) (2 * m + 1 - j) &&
    Nat.beq (16 * (m * (m + 1) - (m - j) * ((m - j) + 1)) ^ 2) ((4 * j * (2 * m + 1 - j)) ^ 2) &&
    Nat.beq (pw (Nv m j) (Nv m j - 1) 2 (Nv m j - 1)) 1 &&
    Nat.beq (Nat.gcd (pw (Nv m j) ((Nv m j - 1) / (2 * m + 1 - j)) 2
      ((Nv m j - 1) / (2 * m + 1 - j)) - 1) (Nv m j)) 1
lemma Wm {m j : ℕ} (h : w m j = true) :
    ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m * (m + 1) - d * (d + 1)) ^ 2 + 1) := by
  simp only [w, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, W'] at h
  obtain ⟨⟨⟨⟨⟨⟨hj0, hjm⟩, hs⟩, hjs⟩, hv⟩, h1⟩, h2⟩ := h
  exact ⟨m - j, by omega, PK (N := Nv m j) (L hs) hjs (by rw [Nv, hv]) h1 h2⟩
/-- The value of `j` for `m = 2500000 + i`. -/
def Jl : List ℕ := [38, 4, 42, 140, 382, 140, 1160, 144, 350, 62, 238, 24, 76, 66, 162, 1060, 210, 72, 76, 1350, 30, 220, 166, 86, 290, 228, 54, 98, 46, 972, 98, 130, 54, 640, 202, 288, 304, 208, 426, 122, 960, 450, 124, 426, 632, 1850, 640, 134, 136, 862, 300, 224, 18, 20, 442, 30, 150, 38, 246, 252, 428, 274, 14, 1340, 532, 18, 20, 34, 540, 52, 550, 264, 44, 60, 62, 70, 700, 78, 196, 522, 8, 250, 78, 570, 302, 10, 930, 88, 10, 732, 170, 424, 104, 560, 420, 30, 244, 82, 86, 2, 90, 50, 118, 40, 342, 10, 60, 2, 50, 492, 438, 10, 28, 906, 230, 450, 234, 122, 366, 152, 278, 30, 234, 146, 300, 50, 304, 322, 180, 92, 180, 650, 98, 16, 632, 448, 360, 194, 116, 520, 30, 170, 28, 840, 290, 328, 360, 214, 130, 42, 568, 40, 92, 1130, 52, 150, 14, 162, 66, 320, 208, 710, 124, 130, 252, 130, 180, 14, 16, 82, 518, 230, 94, 26, 710, 988, 200, 158, 246, 282, 40, 840, 152, 716, 502, 780, 260, 36, 126, 430, 168, 84, 134, 300, 50, 698, 760, 144, 296, 10, 138, 454, 6, 96, 10, 298, 14, 338, 36, 780, 718, 34, 212, 556, 232, 218, 554, 114, 360, 482, 18, 230, 56, 126, 252, 200, 604, 254, 136, 382, 38, 250, 66, 456, 302, 160, 770, 52, 280, 90, 370, 184, 104, 620, 402, 290, 194, 156, 6, 772, 78, 164, 242, 430, 1002, 88, 400, 176, 316, 562, 98, 4, 34, 866, 862, 370, 570, 62, 46, 582, 580, 4, 42, 236, 660, 8, 130, 4, 246, 602, 18, 14, 74, 76, 1040, 80, 70, 12, 26, 322, 30, 44, 22, 206, 200, 48, 330, 76, 46, 932, 400, 780, 56, 356, 60, 48, 94, 64, 656, 532, 130, 60, 2, 1320, 80, 380, 70, 212, 326, 250, 18, 244, 154, 326, 100, 550, 90, 742, 406, 360, 10, 160, 716, 86, 270, 108, 1034, 24, 20, 290, 100, 134, 58, 376, 350, 128, 540, 38, 116, 72, 210, 14, 4, 750, 760, 460, 164, 64, 516, 320, 158, 204, 102, 70, 430, 620, 820, 354, 110, 112, 40, 204, 196, 96, 122, 50, 64, 42, 100, 360, 210, 364, 52, 20, 1010, 228, 14, 14, 976, 2, 40, 520, 44, 236, 910, 140, 274, 106, 486, 1072, 690, 284, 14, 30, 62, 260, 270, 56, 706, 72, 60, 110, 168, 140, 142, 48, 74, 362, 586, 62, 140, 60, 98, 146, 160, 638, 290, 198, 110, 782, 100, 710, 704, 16, 122, 110, 250, 294, 116, 82, 30, 340, 172, 186, 722, 1240, 110, 104, 210, 1010, 20, 604, 24, 116, 742, 120, 374, 702, 56, 530, 220, 20, 44, 10, 1062, 28, 970, 8, 10, 540, 1328, 380, 94, 866, 20, 28, 14, 52, 40, 272, 170, 444, 38, 86, 282, 468, 284, 58, 180, 2, 438, 60, 82, 286, 690, 140, 444, 2, 616, 660, 78, 74, 28, 426, 1052, 898, 674, 88, 760, 1392, 20, 94, 108, 26, 90, 8, 104, 58, 260, 62, 160, 20, 164, 166, 72, 58, 124, 32, 316, 10, 38, 800, 516, 140, 310, 78, 290, 284, 90, 882, 80, 160, 168, 16, 342, 98, 310, 12, 96, 302, 520, 764, 178, 366, 332, 130, 190, 128, 116, 142, 360, 40, 42, 276, 142, 228, 1284, 8, 66, 152, 20, 580, 26, 986, 22, 368, 530, 162, 170, 32, 78, 80, 2, 40, 2, 100, 180, 54, 550, 252, 110, 20, 58, 120, 100, 198, 104, 68, 76, 680, 820, 490, 212, 140, 160, 210, 790, 166, 50, 130, 228, 20, 98, 346, 432, 148, 70, 72, 586, 220, 860, 314, 72, 126, 322, 48, 710, 52, 130, 240, 58, 30, 98, 70, 72, 20, 110, 108, 296, 1430, 658, 110, 34, 436, 92, 58, 130, 6, 46, 22, 180, 100, 54, 240, 182, 10, 624, 226, 520, 200, 70, 934, 6, 340, 22, 308, 250, 34, 476, 220, 138, 44, 2, 40, 60, 370, 34, 48, 190, 702, 110, 200, 168, 90, 50, 370, 200, 56, 390, 102, 80, 1600, 78, 760, 460, 338, 14, 268, 90, 2, 420, 84, 98, 286, 612, 68, 240, 18, 430, 40, 170, 230, 228, 66, 50, 10, 20, 268, 160, 162, 140, 144, 48, 26, 70, 90, 134, 22, 50, 182, 28, 20, 22, 36, 150, 38, 184, 174, 56, 160, 138, 40, 178, 746, 82, 10, 290, 14, 76, 12, 58, 340, 254, 76, 460, 50, 170, 54, 120, 212, 130, 180, 92, 750, 210, 8, 214, 54, 106, 250, 1068, 164, 58, 116, 62, 28, 464, 266, 150, 152, 100, 804, 18, 176, 882, 90, 50, 132, 30, 32, 658, 800, 296, 660, 210, 148, 250, 56, 400, 202, 140, 44, 162, 120, 290, 130, 90, 134, 196, 312, 230, 190, 194, 80, 142, 188, 544, 42, 230, 80, 438, 14, 164, 160, 452, 58, 24, 2, 170, 280, 488, 20, 12, 186, 392, 190, 240, 4, 130, 50, 250, 90, 6, 436, 60, 270, 40, 16, 6, 632, 240, 74, 14, 220, 162, 40, 810, 228, 440, 12, 300, 44, 96, 420, 170, 430, 140, 142, 30, 420, 40, 114, 2, 40, 10, 578, 4, 232, 966, 130, 168, 860, 26, 66, 390, 248, 234, 8, 10, 840, 390, 44, 18, 26, 1270, 430, 54, 124, 436, 170, 500, 244, 26, 136, 490, 450, 730, 36, 146, 112, 360, 660, 742, 706, 122, 238, 84, 74, 406, 90, 140, 94, 84, 300, 290, 508, 680, 154, 310, 312, 100, 84, 126, 800, 102, 390, 64, 66, 170, 580, 120, 564, 232, 480, 260, 548, 214, 336, 226, 352, 158, 460, 138, 140, 502, 708, 174, 4, 226, 180, 670, 114, 176, 520, 22, 278, 124, 186, 176, 32, 580, 500, 184, 640, 200, 650, 144, 312, 836, 330, 318, 310, 204, 276, 220, 270, 560, 226, 286, 212, 280, 304, 218, 76, 310, 338, 550, 534, 566, 20, 330]
/-- Row test. -/
def r (m : ℕ) : Bool := w m (Jl.getD (m - 2500000) 0)

lemma T0 : ((List.range 501).all fun k => r (2500000 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 500).all fun k => r (2500501 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 2500000 ≤ n) (h2 : n < 2501001) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 2500501 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  exact key _ _ T1 (by omega) (by omega)

end OMA.A219791rb

open OMA.A219791rb in
theorem OMA.solution : OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2
  exact Wm (T m (by omega) (by omega))
