import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897

open Finset OMA.S_oeis_a322051

private def sqBit (x y : ℤ) : ℕ := (524800 + 1024*x + y).toNat

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

private def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 1026) (u >>> 2049) (u <<< 1022) (u <<< 2047)
    (u >>> 1022) (u >>> 2047) (u <<< 1026) (u <<< 2049)

private def packed : ℕ → ℕ
  | 0 => 1 <<< 524800
  | n+1 => nextPacked (packed n)

private lemma singleBit (a b c d e f g h i : ℕ) :
    (uniqueEight a b c d e f g h).testBit i = true ↔
      (a.testBit i).toNat +
      (b.testBit i).toNat +
      (c.testBit i).toNat +
      (d.testBit i).toNat +
      (e.testBit i).toNat +
      (f.testBit i).toNat +
      (g.testBit i).toNat +
      (h.testBit i).toNat = 1 := by
  have hh : ∀ a b c d e f g h : Bool,
      ((a || b || c || d || e || f || g || h) ^^
    ((a && b) || (c && d) || (e && f) || (g && h) ||
      ((a || b) && (c || d)) || ((e || f) && (g || h)) ||
      ((a || b || c || d) && (e || f || g || h)))) = true ↔
        a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat = 1 := by
    decide +kernel
  simp only [uniqueEight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact hh _ _ _ _ _ _ _ _

private def alive (n : ℕ) (p : ℤ × ℤ) := decide (p ∈ gen n)

private lemma nbCount (n : ℕ) (x y : ℤ) :
    ((nbrs (x, y)).filter (· ∈ gen n)).card =
    (alive n (x + 1, y + 2)).toNat +
    (alive n (x + 2, y + 1)).toNat +
    (alive n (x - 1, y + 2)).toNat +
    (alive n (x - 2, y + 1)).toNat +
    (alive n (x + 1, y - 2)).toNat +
    (alive n (x + 2, y - 1)).toNat +
    (alive n (x - 1, y - 2)).toNat +
    (alive n (x - 2, y - 1)).toNat := by
  rw [card_filter, nbrs, sum_image (by intro a _ b _ h; exact add_left_cancel h)]
  unfold knight
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  have ha (p : ℤ × ℤ) : (alive n p).toNat = if p ∈ gen n then 1 else 0 := by
    by_cases h : p ∈ gen n <;> simp [alive, h]
  simp only [ha, Prod.mk_add_mk, sub_eq_add_neg, add_assoc]

private lemma ruleStep (n : ℕ) (x y : ℤ) :
    (x, y) ∈ gen (n + 1) ↔ (x, y) ∈ gen n ∨
      ((nbrs (x, y)).filter (· ∈ gen n)).card = 1 := by
  rw [gen, mem_union, mem_filter]
  constructor
  · exact fun h => h.imp_right fun g => g.2.2
  rintro (h | h)
  · exact Or.inl h
  by_cases old : (x, y) ∈ gen n
  · exact Or.inl old
  have pos := card_pos.mp (show 0 < ((nbrs (x, y)).filter (· ∈ gen n)).card by omega)
  obtain ⟨a, ha⟩ := pos
  obtain ⟨hn, hm⟩ := mem_filter.mp ha
  refine Or.inr ⟨mem_biUnion.mpr ⟨a, hm, ?_⟩, old, h⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
  have sym : ∀ d ∈ knight, -d ∈ knight := by decide
  exact mem_image.mpr ⟨-d, sym d hd, by simp⟩

private lemma bit_one (k i : ℕ) : ((1 : ℕ) <<< k).testBit i = true ↔ k = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

set_option maxHeartbeats 1600000 in
private lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 512 ∧ -x + 2*n ≤ 512)
    (hy : y + 2*n ≤ 512 ∧ -y + 2*n ≤ 512) :
    (packed n).testBit (sqBit x y) = alive n (x, y) := by
  induction n generalizing x y with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp only [packed, bit_one, alive, gen, mem_singleton, Prod.mk.injEq, sqBit, decide_eq_true_iff]
    omega
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    rw [packed, nextPacked, Nat.testBit_or, Bool.or_eq_true, singleBit]
    rw [ih x y (by omega) (by omega)]
    have w0 : (packed n >>> 1026).testBit (sqBit x y) = alive n (x + 1, y + 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w0]
    have w1 : (packed n >>> 2049).testBit (sqBit x y) = alive n (x + 2, y + 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w1]
    have w2 : (packed n <<< 1022).testBit (sqBit x y) = alive n (x - 1, y + 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w2]
    have w3 : (packed n <<< 2047).testBit (sqBit x y) = alive n (x - 2, y + 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w3]
    have w4 : (packed n >>> 1022).testBit (sqBit x y) = alive n (x + 1, y - 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w4]
    have w5 : (packed n >>> 2047).testBit (sqBit x y) = alive n (x + 2, y - 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w5]
    have w6 : (packed n <<< 1026).testBit (sqBit x y) = alive n (x - 1, y - 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w6]
    have w7 : (packed n <<< 2049).testBit (sqBit x y) = alive n (x - 2, y - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w7]
    rw [show alive (n + 1) (x, y) = true ↔ (x, y) ∈ gen (n + 1) by simp [alive],
      ruleStep, nbCount]
    simp [alive]

private def rangeBand (x lo hi : ℕ) : ℕ :=
  if lo < hi then ((1 <<< (hi - lo)) - 1) <<< (524800 + 1024 * x + lo) else 0

private def rayBit (x : ℕ) : ℕ :=
  if 54 ≤ x ∧ x ≤ 64 then 1 <<< (524800 + 1024 * x + (160 - 2 * x)) else 0

private def colBand (x : ℕ) : ℕ :=
  if 65 ≤ x then
    rangeBand x (max 32 (2 * x - 108)) x
  else
    rangeBand x (max 45 (160 - 2 * x)) x ||| rayBit x

private def triMask : ℕ → ℕ
  | 0 => 0
  | x + 1 => triMask x ||| colBand x

private lemma rangeBand_hit (x lo hi y : ℕ) (hlo : lo ≤ y) (hhi : y < hi) :
    (rangeBand x lo hi).testBit (524800 + 1024 * x + y) = true := by
  unfold rangeBand
  rw [if_pos (by omega), Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  omega

private lemma colBand_hit (x y : ℕ) (hy32 : 32 ≤ y) (hyx : y < x)
    (hleft : 160 ≤ 2 * x + y) (hright : 2 * x ≤ y + 108)
    (hcut : 45 ≤ y ∨ 65 ≤ x ∨ 2 * x + y = 160) :
    (colBand x).testBit (524800 + 1024 * x + y) = true := by
  unfold colBand
  by_cases hx65 : 65 ≤ x
  · rw [if_pos hx65]
    exact rangeBand_hit x _ _ y (by simp only [Nat.max_le]; omega) hyx
  · rw [if_neg hx65, Nat.testBit_or, Bool.or_eq_true]
    rcases hcut with hy45 | hx65' | hray
    · exact Or.inl (rangeBand_hit x _ _ y (by simp only [Nat.max_le]; omega) hyx)
    · exact (hx65 hx65').elim
    · right
      unfold rayBit
      rw [if_pos (by omega), bit_one]
      omega

private lemma triMask_hit (m x y : ℕ) (hx : x < m) (hy32 : 32 ≤ y) (hyx : y < x)
    (hleft : 160 ≤ 2 * x + y) (hright : 2 * x ≤ y + 108)
    (hcut : 45 ≤ y ∨ 65 ≤ x ∨ 2 * x + y = 160) :
    (triMask m).testBit (524800 + 1024 * x + y) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [triMask, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (by omega : x ≤ m) with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (colBand_hit x y hy32 hyx hleft hright hcut)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma sector16_clear :
    ((packed 48 ^^^ (packed 48 &&& (packed 112 >>> 98400))) &&& triMask 108) = 0 := by
  decide +kernel

private lemma sector16 (m n : ℕ) (hm : m = 7 * 2^4) (hn : n = 3 * 2^4) :
    ∀ a b : ℤ, b < a + 32 → 0 ≤ b → 0 ≤ 2*a + b → 2*a - b ≤ 12 →
      (2*a < b ∨ b < 4) → (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0) →
      (64 + a, 32 + b) ∈ gen n → (160 + a, 128 + b) ∈ gen m := by
  have hm112 : m = 112 := by rw [hm]; decide
  have hn48 : n = 48 := by rw [hn]; decide
  have hv : ((packed n ^^^ (packed n &&& (packed m >>> 98400))) &&& triMask 108) = 0 := by
    rw [hm112, hn48]; exact sector16_clear
  intro a b hlt hb h2ab hhi _ hcut hlive
  by_contra hnot
  let x : ℤ := 64 + a
  let y : ℤ := 32 + b
  have hn_bit : (packed n).testBit (sqBit x y) = true := by
    rw [readPacked n x y (by dsimp only [x]; omega) (by dsimp only [y]; omega)]
    exact decide_eq_true hlive
  have hsh_bit : (packed m >>> 98400).testBit (sqBit x y) = false := by
    rw [Nat.testBit_shiftRight, show 98400 + sqBit x y = sqBit (160 + a) (128 + b) by
      unfold sqBit; dsimp only [x, y]; omega]
    rw [readPacked m (160 + a) (128 + b) (by omega) (by omega)]
    exact decide_eq_false hnot
  have hxn : x.toNat < 108 := by dsimp only [x]; omega
  have hsq : sqBit x y = 524800 + 1024 * x.toNat + y.toNat := by
    unfold sqBit; dsimp only [x, y]; omega
  have tm : (triMask 108).testBit (sqBit x y) = true := by
    rw [hsq]
    exact triMask_hit 108 x.toNat y.toNat hxn
      (by dsimp only [x, y]; omega)
      (by dsimp only [x, y]; omega)
      (by dsimp only [x, y]; omega)
      (by dsimp only [x, y]; omega)
      (by dsimp only [x, y]; omega)
  have hzero := congrArg (fun u : ℕ => u.testBit (sqBit x y)) hv
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hn_bit, hsh_bit, tm, Nat.zero_testBit] at hzero
  simp only [Bool.and_false, Bool.xor_false, Bool.and_self] at hzero
  exact Bool.noConfusion hzero

theorem OMA.solution :
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk s a b hlt hb h2ab hhi hinner hcut hlive
  have hs16 : s = 16 := by dsimp only [s]; rw [hk]; norm_num
  have hm : 7 * 2^k = 7 * 2^4 := by rw [hk]
  have hn : 3 * 2^k = 3 * 2^4 := by rw [hk]
  have hp1 : (4*s + a, 2*s + b) = (64 + a, 32 + b) := by
    rw [hs16]; ext <;> dsimp only <;> ring
  have hp2 : (160 + a, 128 + b) = (10*s + a, 8*s + b) := by
    rw [hs16]; ext <;> dsimp only <;> ring
  exact hp2 ▸ sector16 (7 * 2^k) (3 * 2^k) hm hn a b
    (by omega) hb h2ab hhi hinner hcut (hp1 ▸ hlive)
