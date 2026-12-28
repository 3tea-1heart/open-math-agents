import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1

-- Step OeisA219791.conjecture_1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA219791.conjecture_1.R1.H2.R1.H1.R1
-- H1 := ∀ m : ℕ, 2500000 < m → m ≤ 2501000 → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1)
namespace OMA.A219791ra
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
def Nv (m j : ℕ) : ℕ := 16 * (m ^ 2 - (m - j) ^ 2) ^ 2 + 1
/-- Witness test for `d = m - j`: with `s = 2 * m - j` prime and `4 * j < s`, the number is
`(4 * j * s) ^ 2 + 1` and base 2 passes the Pocklington test for the prime `s`. -/
def w (m j : ℕ) : Bool :=
  Nat.blt 0 j && Nat.ble j m && pb (2 * m - j) && Nat.blt (4 * j) (2 * m - j) &&
    Nat.beq (16 * (m ^ 2 - (m - j) ^ 2) ^ 2) ((4 * j * (2 * m - j)) ^ 2) &&
    Nat.beq (pw (Nv m j) (Nv m j - 1) 2 (Nv m j - 1)) 1 &&
    Nat.beq (Nat.gcd (pw (Nv m j) ((Nv m j - 1) / (2 * m - j)) 2
      ((Nv m j - 1) / (2 * m - j)) - 1) (Nv m j)) 1
lemma Wm {m j : ℕ} (h : w m j = true) :
    ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m ^ 2 - d ^ 2) ^ 2 + 1) := by
  simp only [w, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, W'] at h
  obtain ⟨⟨⟨⟨⟨⟨hj0, hjm⟩, hs⟩, hjs⟩, hv⟩, h1⟩, h2⟩ := h
  exact ⟨m - j, by omega, PK (N := Nv m j) (L hs) hjs (by rw [Nv, hv]) h1 h2⟩
/-- The value of `j` for `m = 2500001 + i`. -/
def Jl : List ℕ := [321, 47, 93, 129, 47, 51, 125, 233, 85, 21, 65, 75, 15, 65, 81, 165, 85, 375, 159, 413, 85, 605, 35, 135, 357, 91, 295, 255, 535, 61, 51, 295, 153, 599, 113, 205, 437, 343, 295, 123, 5, 457, 125, 679, 211, 225, 17, 135, 605, 143, 505, 545, 143, 145, 149, 1, 115, 15, 295, 19, 41, 175, 475, 195, 251, 21, 135, 175, 25, 207, 131, 187, 45, 299, 369, 525, 647, 285, 159, 83, 841, 927, 53, 759, 59, 71, 307, 723, 815, 69, 401, 17, 33, 299, 23, 115, 245, 263, 349, 243, 541, 577, 5, 259, 133, 45, 347, 55, 1395, 7, 145, 27, 125, 15, 153, 31, 235, 303, 769, 153, 41, 287, 85, 35, 89, 945, 725, 43, 409, 3, 101, 505, 53, 499, 7, 105, 395, 25, 315, 83, 115, 557, 35, 75, 123, 191, 907, 33, 385, 43, 215, 1127, 205, 375, 377, 651, 425, 215, 19, 63, 11, 325, 5, 115, 67, 251, 35, 175, 389, 1, 31, 87, 95, 615, 39, 241, 505, 243, 835, 49, 401, 415, 55, 155, 209, 211, 605, 125, 429, 267, 221, 217, 65, 1655, 69, 195, 527, 75, 99, 1, 391, 405, 325, 109, 153, 31, 247, 735, 305, 21, 461, 757, 3, 465, 131, 351, 665, 125, 745, 429, 191, 247, 233, 665, 111, 131, 65, 1335, 765, 79, 451, 65, 505, 355, 171, 215, 75, 95, 515, 519, 321, 485, 165, 65, 179, 621, 95, 245, 25, 9, 341, 865, 543, 119, 309, 731, 347, 403, 129, 97, 265, 645, 23, 229, 27, 275, 135, 63, 899, 159, 1875, 467, 43, 45, 59, 1245, 5, 403, 169, 9, 241, 15, 143, 5, 97, 251, 1247, 73, 39, 37, 325, 585, 95, 49, 39, 511, 295, 123, 175, 51, 281, 967, 103, 345, 29, 415, 75, 235, 99, 299, 71, 735, 75, 239, 79, 51, 245, 85, 75, 101, 775, 1007, 395, 309, 269, 541, 27, 105, 109, 583, 281, 785, 123, 165, 13, 121, 1487, 565, 279, 137, 101, 427, 143, 125, 1, 141, 295, 133, 9, 499, 51, 77, 905, 19, 59, 11, 27, 65, 455, 229, 21, 557, 13, 305, 79, 31, 477, 185, 195, 39, 55, 195, 255, 409, 37, 675, 97, 133, 369, 71, 75, 225, 115, 9, 113, 191, 87, 153, 19, 357, 21, 245, 363, 825, 89, 211, 395, 485, 109, 59, 1001, 57, 243, 409, 49, 161, 67, 33, 35, 43, 241, 27, 745, 439, 117, 41, 57, 213, 149, 151, 155, 295, 55, 89, 347, 55, 315, 5, 235, 9, 101, 607, 15, 715, 183, 81, 677, 325, 2765, 19, 331, 1287, 25, 325, 9, 95, 117, 1163, 275, 361, 801, 247, 255, 5, 7, 151, 365, 265, 15, 17, 131, 267, 65, 169, 3, 231, 245, 13, 15, 199, 145, 605, 65, 385, 99, 1361, 15, 75, 619, 411, 45, 35, 175, 45, 31, 315, 287, 263, 219, 1017, 5, 7, 125, 365, 13, 195, 247, 73, 609, 73, 255, 87, 293, 459, 83, 25, 495, 23, 235, 331, 105, 247, 25, 815, 127, 31, 15, 55, 115, 59, 61, 25, 53, 25, 199, 135, 397, 843, 1425, 41, 85, 147, 143, 309, 3, 191, 525, 453, 59, 9, 101, 35, 85, 65, 161, 301, 335, 173, 195, 33, 125, 447, 23, 1229, 39, 41, 317, 643, 189, 143, 1, 825, 125, 199, 9, 5, 67, 345, 119, 139, 21, 55, 123, 59, 31, 175, 177, 85, 69, 89, 185, 507, 3, 479, 103, 171, 55, 525, 129, 17, 55, 117, 163, 639, 203, 401, 507, 405, 275, 7, 131, 155, 345, 189, 121, 451, 195, 145, 529, 23, 25, 97, 53, 35, 63, 485, 115, 183, 149, 247, 241, 315, 175, 15, 47, 1, 57, 135, 25, 139, 11, 1315, 93, 185, 37, 285, 185, 113, 75, 261, 31, 1027, 35, 55, 1, 41, 5, 123, 125, 319, 1, 527, 143, 9, 221, 395, 15, 413, 535, 13, 21, 385, 25, 29, 263, 265, 167, 163, 789, 137, 175, 2167, 485, 265, 31, 155, 47, 123, 239, 71, 55, 245, 163, 25, 203, 511, 247, 203, 475, 81, 21, 5, 393, 1425, 223, 321, 455, 313, 165, 9, 775, 427, 173, 205, 103, 21, 17, 243, 75, 41, 561, 17, 5, 195, 9, 131, 27, 1613, 5, 537, 461, 517, 13, 5, 151, 31, 177, 65, 675, 53, 71, 165, 563, 25, 49, 41, 307, 85, 425, 247, 61, 165, 65, 145, 93, 325, 187, 63, 85, 79, 15, 227, 75, 305, 67, 31, 465, 323, 999, 33, 41, 37, 93, 95, 123, 141, 227, 93, 615, 233, 291, 567, 203, 259, 89, 5, 7, 135, 439, 1, 75, 5, 175, 1605, 173, 91, 555, 145, 345, 41, 35, 277, 63, 175, 301, 711, 295, 433, 165, 139, 115, 665, 355, 165, 63, 485, 307, 23, 529, 73, 371, 245, 213, 195, 83, 715, 5, 155, 79, 207, 161, 717, 413, 235, 169, 191, 275, 213, 119, 121, 411, 365, 23, 39, 41, 125, 277, 23, 379, 193, 135, 305, 1183, 149, 143, 565, 135, 235, 1075, 21, 295, 217, 275, 515, 9, 21, 175, 15, 399, 41, 235, 185, 365, 99, 51, 41, 567, 255, 395, 49, 51, 5, 103, 5, 577, 1951, 635, 13, 129, 221, 1021, 645, 645, 209, 3, 71, 25, 123, 39, 19, 375, 987, 325, 345, 23, 31, 247, 125, 19, 129, 41, 397, 45, 65, 61, 741, 47, 115, 69, 77, 115, 45, 83, 149, 423, 635, 95, 313, 405, 91, 355, 65, 433, 255, 107, 391, 475, 185, 425, 99, 101, 55, 343, 89, 437, 475, 597, 1163, 129, 113, 181, 325, 635, 149, 529, 125, 115, 775, 119, 121, 231, 165, 215, 229, 267, 241, 895, 683, 1135, 111, 615, 727, 15, 149, 181, 25, 1277, 503, 285, 17, 941, 777, 525, 1235, 183, 245, 145, 513, 639, 527, 255, 557, 553, 919, 221, 61, 1057, 563, 1579, 237, 561, 245, 2185, 429, 23, 25, 315, 73, 255, 221]
/-- Row test. -/
def r (m : ℕ) : Bool := w m (Jl.getD (m - 2500001) 0)

lemma T0 : ((List.range 501).all fun k => r (2500001 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 499).all fun k => r (2500502 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 2500001 ≤ n) (h2 : n < 2501001) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 2500502 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  exact key _ _ T1 (by omega) (by omega)

end OMA.A219791ra

open OMA.A219791ra in
theorem OMA.solution : OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro m h1 h2
  exact Wm (T m (by omega) (by omega))
