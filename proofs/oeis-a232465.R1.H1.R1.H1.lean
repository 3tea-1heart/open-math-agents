import OMAReductions.R_oeis_a232465_R1_H1_R1

-- Credit: @jmillertasirio

-- Step: Sun's conjecture for 1 <= n <= 301. pc is trial division, proved equivalent to Nat.Prime. A
-- chain check over the first 300 primes (each prime, exactly one prime in each gap [a, b)) gives
-- Nat.count Nat.Prime at each of them, hence Nat.nth through Nat.nth_count. W lists, for each n
-- other than 1, 3, 6, a k <= n / 2 with prime k + prime (n - k) - 1 prime (always k <= 22).

namespace OMA.P_oeis_a232465_R1_H1_R1_H1

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else (n % d != 0) && td n f (d + 1)

def pc (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m hdm hm hmm hdvd
    simp only [td] at h
    split_ifs at h with hlt
    · exact lt_irrefl _ (lt_of_lt_of_le hlt ((Nat.mul_le_mul hdm hdm).trans hmm))
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hlt' (by omega) hmm hdvd

theorem td_complete (n : ℕ) : ∀ f d, (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d h
    simp only [td]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h0 => h d le_rfl (not_lt.1 hlt) (Nat.dvd_of_mod_eq_zero h0),
        ih (d + 1) (fun m hm => h m (by omega))⟩

theorem pc_iff (n : ℕ) : pc n = true ↔ Nat.Prime n := by
  unfold pc
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hle := Nat.minFac_le (by omega : 0 < n)
    rw [pow_two] at hsq
    exact td_sound n n 2 ht n.minFac hmf.two_le (by omega) hsq (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, td_complete n n 2 (fun m hm hmm hdvd => ?_)⟩
    rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl
    · omega
    · have := hp.two_le
      nlinarith

def gc (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => gc a g + if pc (a + g) then 1 else 0

theorem gc_eq (a : ℕ) : ∀ g, Nat.count (fun k => Nat.Prime (a + k)) g = gc a g := by
  intro g
  induction g with
  | zero => simp [gc]
  | succ g ih =>
    rw [Nat.count_succ, ih, gc]
    have e : (pc (a + g) = true) ↔ Nat.Prime (a + g) := pc_iff _
    by_cases h : Nat.Prime (a + g) <;> simp [h, e]

def ok : List ℕ → Bool
  | [] => true
  | [a] => pc a
  | a :: b :: rest => pc a && decide (a < b) && (gc a (b - a) == 1) && ok (b :: rest)

theorem ok_sound : ∀ (L : List ℕ) (c a : ℕ), ok (a :: L) = true → Nat.count Nat.Prime a = c →
    ∀ i, i < L.length + 1 →
      Nat.count Nat.Prime ((a :: L).getD i 0) = c + i ∧ Nat.Prime ((a :: L).getD i 0) := by
  intro L
  induction L with
  | nil =>
    intro c a hok hc i hi
    simp only [ok] at hok
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨by simpa using hc, by simpa using (pc_iff a).1 hok⟩
  | cons b rest ih =>
    intro c a hok hc i hi
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hpa, hab⟩, hg⟩, hrest⟩ := hok
    have hcb : Nat.count Nat.Prime b = c + 1 := by
      have e : b = a + (b - a) := by omega
      rw [e, Nat.count_add, gc_eq, hg, hc]
    cases i with
    | zero => exact ⟨by simpa using hc, by simpa using (pc_iff a).1 hpa⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := ih (c + 1) b hrest hcb i (by simp at hi; omega)
      refine ⟨?_, ?_⟩
      · rw [List.getD_cons_succ, h1]
        ring
      · rw [List.getD_cons_succ]
        exact h2

def LT : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]

def W : List ℕ := [0, 0, 1, 0, 2, 2, 0, 2, 4, 2, 4, 3, 2, 4, 6, 2, 4, 3, 7, 2, 4, 6, 2, 4, 6, 3, 5, 4, 2, 4, 2, 4, 3, 11, 3, 2, 4, 2, 8, 5, 4, 3, 5, 2, 4, 2, 8, 2, 4, 7, 8, 2, 4, 3, 2, 4, 6, 10, 4, 2, 4, 6, 2, 4, 6, 11, 2, 4, 3, 16, 8, 2, 11, 3, 6, 4, 9, 4, 3, 5, 4, 3, 9, 2, 6, 2, 6, 5, 3, 5, 4, 2, 4, 3, 8, 8, 3, 6, 3, 6, 2, 14, 8, 6, 4, 11, 2, 4, 6, 4, 9, 2, 4, 6, 4, 2, 4, 6, 2, 13, 3, 6, 2, 4, 6, 3, 11, 4, 7, 11, 5, 16, 5, 4, 3, 5, 7, 3, 5, 3, 6, 6, 2, 5, 2, 6, 2, 4, 7, 8, 2, 4, 3, 14, 2, 4, 3, 8, 3, 10, 14, 6, 3, 10, 4, 4, 3, 10, 4, 4, 6, 4, 3, 2, 4, 2, 9, 5, 2, 14, 2, 6, 5, 4, 2, 4, 3, 18, 4, 4, 6, 4, 2, 6, 11, 12, 5, 18, 4, 4, 6, 3, 9, 2, 4, 6, 4, 10, 2, 5, 3, 2, 4, 6, 2, 4, 3, 2, 14, 14, 4, 8, 4, 4, 6, 21, 22, 2, 4, 3, 13, 4, 2, 4, 6, 4, 2, 11, 2, 4, 3, 8, 4, 10, 13, 6, 6, 3, 5, 4, 3, 9, 3, 6, 3, 2, 4, 3, 2, 4, 6, 4, 8, 5, 2, 4, 6, 2, 4, 11, 2, 5, 11, 6, 5, 4, 4, 4, 6, 2, 4, 6, 8, 11, 5, 11, 6, 9, 2, 4, 2, 4, 8, 11, 5, 4, 2, 6, 2, 10, 12, 8]

def allOK : Bool := (List.range 302).all fun n =>
  decide (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 6) ||
    (decide (0 < W.getD n 0) && decide (2 * W.getD n 0 ≤ n) &&
      pc ((2 :: LT).getD (W.getD n 0 - 1) 0 + (2 :: LT).getD (n - W.getD n 0 - 1) 0 - 1))

theorem okL : ok (2 :: LT) = true := by decide +kernel

theorem lenL : LT.length = 299 := by decide +kernel

theorem allOK_t : allOK = true := by decide +kernel

theorem nthL (j : ℕ) (hj : j < 300) : Nat.nth Nat.Prime j = (2 :: LT).getD j 0 := by
  have hc0 : Nat.count Nat.Prime 2 = 0 := by
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [Nat.not_prime_zero, Nat.not_prime_one]
  obtain ⟨h1, h2⟩ := ok_sound LT 0 2 okL hc0 j (by rw [lenL]; omega)
  have := Nat.nth_count h2
  rw [h1, zero_add] at this
  exact this

end OMA.P_oeis_a232465_R1_H1_R1_H1

open OMA.P_oeis_a232465_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a232465_R1_H1_R1.H1 := by
  intro n hn1 hn2 hno
  by_contra hnot
  apply hno
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
  have hn' : ¬ (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 6) := by omega
  have h := allOK_t
  unfold allOK at h
  have hall := List.all_eq_true.1 h n (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true] at hall
  rcases hall with h' | h'
  · exact absurd (of_decide_eq_true h') hn'
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hk0, hk2⟩, hp⟩ := h'
    refine ⟨W.getD n 0, hk0, hk2, ?_⟩
    unfold OMA.S_oeis_a232465.prime
    rw [nthL _ (by omega), nthL _ (by omega)]
    exact (pc_iff _).1 hp

