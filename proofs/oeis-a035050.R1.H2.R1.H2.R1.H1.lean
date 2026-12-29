import OMAReductions.R_oeis_a035050_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A035050
-- Credit: @PythonProgrammer77

-- Repeated squaring with an explicit budget of bits.
private def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e => ((mpow p a n (e/2))^2 * a^(e%2)) % p

private lemma mpow_eq (p a n e : ℕ) (h : e < 2^n) :
    (a : ZMod p)^e = ↑(mpow p a n e) := by
  induction n generalizing e with
  | zero =>
    simp only [pow_zero] at h
    simp [mpow, show e = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at h
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← ih (e/2) (by omega), ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

private def lucasOK (p a : ℕ) : Bool :=
  decide (1 < p ∧ p < 2^320 ∧ mpow p a 320 (p-1) = 1 ∧
    ∀ q ∈ (p-1).primeFactors, mpow p a 320 ((p-1)/q) % p ≠ 1)

private lemma certified (p a : ℕ) (hc : lucasOK p a = true) : p.Prime := by
  simp only [lucasOK, decide_eq_true_eq] at hc
  obtain ⟨hp, hu, hpow, hf⟩ := hc
  refine lucas_primality p a ?_ ?_
  · rw [mpow_eq p a 320 _ (by omega), hpow, Nat.cast_one]
  intro q hq hd he
  have he' : (p-1)/q < 2^320 := (Nat.div_le_self _ _).trans_lt (by omega)
  rw [mpow_eq p a 320 _ he'] at he
  apply hf q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩)
  exact (ZMod.val_natCast _ _).symm.trans
    ((congrArg ZMod.val he).trans (by simpa using ZMod.val_natCast_of_lt hp))

private def good (n : ℕ) : Prop :=
  ∃ s t : ℕ, 1 ≤ s ∧ s < 2^n ∧ (s*2^n+1).Prime ∧
    s < 2*t ∧ t < 2^(n+1) ∧ (t*2^(n+1)+1).Prime

private def valid (n s g : ℕ) : Bool :=
  lucasOK (s*2^n+1) g

private def checkRows (n s g : ℕ) : List (ℕ × ℕ) → Bool
  | [] => valid n s g
  | (t,a) :: xs =>
    valid n s g && decide (1 ≤ s ∧ s < 2^n ∧ s < 2*t ∧ t < 2^(n+1)) &&
    checkRows (n+1) t a xs

private lemma head_prime {n s g : ℕ} {xs : List (ℕ × ℕ)}
    (h : checkRows n s g xs = true) : (s*2^n+1).Prime := by
  apply certified _ g
  cases xs with
  | nil => exact h
  | cons row xs =>
    obtain ⟨t,a⟩ := row
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private lemma rows_sound {n s g : ℕ} {xs : List (ℕ × ℕ)}
    (h : checkRows n s g xs = true) (m : ℕ) (lo : n ≤ m) (hi : m < n+xs.length) :
    good m := by
  induction xs generalizing n s g with
  | nil => simp at hi; omega
  | cons row xs ih =>
    obtain ⟨t,a⟩ := row
    have hp := head_prime h
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lo.eq_or_lt with he | hlt
    · subst m
      obtain ⟨⟨_,hs,hs',hrel,ht⟩,htail⟩ := h
      exact ⟨s,t,hs,hs',hp,hrel,ht,head_prime htail⟩
    · simp only [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

private def rows0 : List (ℕ × ℕ) :=
  [(1,2), (2,3), (6,5), (6,5), (4,3), (5,3), (3,11), (15,17), (12,11), (9,5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked0 : checkRows 1 1 2 rows0 = true := by decide +kernel

private def rows1 : List (ℕ × ℕ) :=
  [(10,3), (8,3), (7,3), (5,3), (12,10), (9,19), (22,3), (14,3), (13,15), (11,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked1 : checkRows 11 9 5 rows1 = true := by decide +kernel

private def rows2 : List (ℕ × ℕ) :=
  [(25,3), (20,3), (28,3), (33,10), (27,13), (15,31), (12,5), (23,5), (49,3), (35,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked2 : checkRows 21 11 3 rows2 = true := by decide +kernel

private def rows3 : List (ℕ × ℕ) :=
  [(18,7), (24,22), (75,11), (59,3), (30,7), (20,3), (15,7), (12,5), (27,5), (18,5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked3 : checkRows 31 35 3 rows3 = true := by decide +kernel

private def rows4 : List (ℕ × ℕ) :=
  [(18,5), (11,3), (15,7), (35,3), (19,3), (27,5), (15,19), (14,6), (27,11), (14,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked4 : checkRows 41 18 5 rows4 = true := by decide +kernel

private def rows5 : List (ℕ × ℕ) :=
  [(25,3), (20,6), (49,5), (35,6), (27,5), (29,3), (54,5), (62,3), (45,11), (36,11)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked5 : checkRows 51 14 3 rows5 = true := by decide +kernel

private def rows6 : List (ℕ × ℕ) :=
  [(48,10), (36,19), (25,3), (36,7), (33,7), (39,5), (31,3), (23,3), (39,11), (39,7)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked6 : checkRows 61 36 11 rows6 = true := by decide +kernel

private def rows7 : List (ℕ × ℕ) :=
  [(40,3), (23,3), (58,3), (116,3), (60,11), (50,3), (72,13), (44,5), (52,3), (74,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked7 : checkRows 71 39 7 rows7 = true := by decide +kernel

private def rows8 : List (ℕ × ℕ) :=
  [(40,3), (51,11), (37,3), (53,3), (87,7), (75,14), (61,3), (51,5), (28,3), (54,5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked8 : checkRows 81 74 3 rows8 = true := by decide +kernel

private def rows9 : List (ℕ × ℕ) :=
  [(51,10), (29,3), (43,3), (77,3), (57,10), (86,3), (57,7), (219,7), (165,26), (116,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked9 : checkRows 91 54 5 rows9 = true := by decide +kernel

private def rows10 : List (ℕ × ℕ) :=
  [(67,3), (86,3), (81,5), (53,3), (37,3), (105,11), (93,7), (74,3), (60,11), (95,6)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked10 : checkRows 101 116 3 rows10 = true := by decide +kernel

private def rows11 : List (ℕ × ℕ) :=
  [(153,7), (179,3), (115,3), (197,3), (112,3), (66,5), (49,5), (51,11), (162,5), (168,10)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked11 : checkRows 111 95 6 rows11 = true := by decide +kernel

private def rows12 : List (ℕ × ℕ) :=
  [(88,3), (80,17), (88,3), (81,5), (84,5), (84,5), (111,10), (65,6), (144,5), (212,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked12 : checkRows 121 168 10 rows12 = true := by decide +kernel

private def rows13 : List (ℕ × ℕ) :=
  [(126,10), (134,3), (87,7), (225,11), (222,11), (141,7), (103,3), (62,5), (177,11), (116,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked13 : checkRows 131 212 3 rows13 = true := by decide +kernel

private def rows14 : List (ℕ × ℕ) :=
  [(172,3), (99,5), (136,3), (69,7), (70,3), (162,5), (85,3), (191,3), (130,7), (162,5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked14 : checkRows 141 116 3 rows14 = true := by decide +kernel

private def rows15 : List (ℕ × ℕ) :=
  [(126,5), (131,3), (210,11), (147,5), (117,5), (83,3), (43,3), (72,5), (141,5), (198,5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked15 : checkRows 151 162 5 rows15 = true := by decide +kernel

private def rows16 : List (ℕ × ℕ) :=
  [(150,13), (177,5), (93,17), (74,3), (60,33), (95,3), (61,3), (183,5), (93,10), (56,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked16 : checkRows 161 198 5 rows16 = true := by decide +kernel

private def rows17 : List (ℕ × ℕ) :=
  [(202,3), (108,5), (102,7), (95,3), (112,3), (299,3), (294,5), (161,3), (127,3), (83,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked17 : checkRows 171 56 3 rows17 = true := by decide +kernel

private def rows18 : List (ℕ × ℕ) :=
  [(100,3), (116,3), (96,10), (84,13), (52,3), (51,7), (28,3), (45,26), (57,7), (149,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked18 : checkRows 181 83 3 rows18 = true := by decide +kernel

private def rows19 : List (ℕ × ℕ) :=
  [(133,3), (111,5), (163,3), (192,5), (406,3), (219,17), (165,19), (90,7), (85,3), (191,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked19 : checkRows 191 149 3 rows19 = true := by decide +kernel

private def rows20 : List (ℕ × ℕ) :=
  [(135,17), (72,10), (96,7), (65,3), (79,3), (44,3), (42,10), (36,5), (22,3), (99,5)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked20 : checkRows 201 191 3 rows20 = true := by decide +kernel

private def rows21 : List (ℕ × ℕ) :=
  [(73,3), (108,5), (67,3), (41,3), (31,3), (413,3), (220,3), (381,11), (300,7), (395,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked21 : checkRows 211 99 5 rows21 = true := by decide +kernel

private def rows22 : List (ℕ × ℕ) :=
  [(277,3), (245,3), (372,10), (240,7), (163,3), (126,17), (115,3), (116,3), (73,3), (50,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked22 : checkRows 221 395 3 rows22 = true := by decide +kernel

private def rows23 : List (ℕ × ℕ) :=
  [(166,3), (296,3), (268,3), (341,3), (190,3), (134,3), (130,3), (269,3), (136,3), (299,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked23 : checkRows 231 50 3 rows23 = true := by decide +kernel

private def rows24 : List (ℕ × ℕ) :=
  [(220,7), (116,3), (70,3), (203,5), (150,37), (167,3), (207,5), (156,5), (103,3), (86,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked24 : checkRows 241 299 3 rows24 = true := by decide +kernel

private def rows25 : List (ℕ × ℕ) :=
  [(148,3), (135,13), (279,5), (204,11), (130,6), (239,3), (147,17), (182,3), (220,3), (131,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked25 : checkRows 251 86 3 rows25 = true := by decide +kernel

private def rows26 : List (ℕ × ℕ) :=
  [(102,13), (242,3), (136,5), (194,3), (100,3), (51,7), (123,11), (198,5), (130,6), (81,13)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked26 : checkRows 261 131 3 rows26 = true := by decide +kernel

private def rows27 : List (ℕ × ℕ) :=
  [(48,19), (105,13), (54,5), (42,5), (145,3), (81,5), (252,13), (231,17), (250,3), (270,11)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked27 : checkRows 271 81 13 rows27 = true := by decide +kernel

private def rows28 : List (ℕ × ℕ) :=
  [(165,21), (296,3), (175,3), (110,3), (112,3), (77,3), (66,10), (41,3), (37,3), (59,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked28 : checkRows 281 270 11 rows28 = true := by decide +kernel

private def rows29 : List (ℕ × ℕ) :=
  [(286,3), (165,14), (120,13), (162,5), (207,5), (186,5), (142,3), (177,11), (267,5), (428,3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checked29 : checkRows 291 59 3 rows29 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem interval_result (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 300) : good n := by
  by_cases h0 : n < 11
  · exact rows_sound checked0 n (by omega) (by change n < 1 + 10; omega)
  by_cases h1 : n < 21
  · exact rows_sound checked1 n (by omega) (by change n < 11 + 10; omega)
  by_cases h2 : n < 31
  · exact rows_sound checked2 n (by omega) (by change n < 21 + 10; omega)
  by_cases h3 : n < 41
  · exact rows_sound checked3 n (by omega) (by change n < 31 + 10; omega)
  by_cases h4 : n < 51
  · exact rows_sound checked4 n (by omega) (by change n < 41 + 10; omega)
  by_cases h5 : n < 61
  · exact rows_sound checked5 n (by omega) (by change n < 51 + 10; omega)
  by_cases h6 : n < 71
  · exact rows_sound checked6 n (by omega) (by change n < 61 + 10; omega)
  by_cases h7 : n < 81
  · exact rows_sound checked7 n (by omega) (by change n < 71 + 10; omega)
  by_cases h8 : n < 91
  · exact rows_sound checked8 n (by omega) (by change n < 81 + 10; omega)
  by_cases h9 : n < 101
  · exact rows_sound checked9 n (by omega) (by change n < 91 + 10; omega)
  by_cases h10 : n < 111
  · exact rows_sound checked10 n (by omega) (by change n < 101 + 10; omega)
  by_cases h11 : n < 121
  · exact rows_sound checked11 n (by omega) (by change n < 111 + 10; omega)
  by_cases h12 : n < 131
  · exact rows_sound checked12 n (by omega) (by change n < 121 + 10; omega)
  by_cases h13 : n < 141
  · exact rows_sound checked13 n (by omega) (by change n < 131 + 10; omega)
  by_cases h14 : n < 151
  · exact rows_sound checked14 n (by omega) (by change n < 141 + 10; omega)
  by_cases h15 : n < 161
  · exact rows_sound checked15 n (by omega) (by change n < 151 + 10; omega)
  by_cases h16 : n < 171
  · exact rows_sound checked16 n (by omega) (by change n < 161 + 10; omega)
  by_cases h17 : n < 181
  · exact rows_sound checked17 n (by omega) (by change n < 171 + 10; omega)
  by_cases h18 : n < 191
  · exact rows_sound checked18 n (by omega) (by change n < 181 + 10; omega)
  by_cases h19 : n < 201
  · exact rows_sound checked19 n (by omega) (by change n < 191 + 10; omega)
  by_cases h20 : n < 211
  · exact rows_sound checked20 n (by omega) (by change n < 201 + 10; omega)
  by_cases h21 : n < 221
  · exact rows_sound checked21 n (by omega) (by change n < 211 + 10; omega)
  by_cases h22 : n < 231
  · exact rows_sound checked22 n (by omega) (by change n < 221 + 10; omega)
  by_cases h23 : n < 241
  · exact rows_sound checked23 n (by omega) (by change n < 231 + 10; omega)
  by_cases h24 : n < 251
  · exact rows_sound checked24 n (by omega) (by change n < 241 + 10; omega)
  by_cases h25 : n < 261
  · exact rows_sound checked25 n (by omega) (by change n < 251 + 10; omega)
  by_cases h26 : n < 271
  · exact rows_sound checked26 n (by omega) (by change n < 261 + 10; omega)
  by_cases h27 : n < 281
  · exact rows_sound checked27 n (by omega) (by change n < 271 + 10; omega)
  by_cases h28 : n < 291
  · exact rows_sound checked28 n (by omega) (by change n < 281 + 10; omega)
  exact rows_sound checked29 n (by omega) (by change n < 291 + 10; omega)

theorem OMA.solution : OMA.R_oeis_a035050_R1_H2_R1_H2_R1.H1 := by
  intro n least hu hl _ _ _ _ hmin _ _ _
  obtain ⟨s,t,hs,_,hp,ht,hb,hq⟩ := interval_result n (by omega) hu
  have hle : least ≤ s := by
    by_contra! hh
    exact hmin s hs hh hp
  refine ⟨2*t, by omega, even_two_mul t, ?_, ?_⟩
  · rw [pow_succ] at hb
    omega
  · rw [pow_succ] at hq
    rwa [show 2*t*2^n+1 = t*(2^n*2)+1 by ring]
