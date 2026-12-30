import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388928

/-!
# Separation of base scale `m = 4` from `m ≥ 5` for inner-cone and tip-corner sector transfer

Splits the inner-cone and tip-corner sector transfer `(4*s + a, 2*s + b) ∈ gen (3*2^m) →
(10*s + a, 8*s + b) ∈ gen (7*2^m)` (`2*a < b ∨ b < 4`) between:
1. `H1`: Finite base scale `m = 4` (`s = 16`, comparing `gen 48` with `gen 112`).
2. `H2`: Scales `m ≥ 5` (where `s = 2^m ≥ 32` unlocks scale-`m` `KnightGate`).
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a322051

/-- Base-scale inner-cone and tip-corner sector transfer at `m = 4` (`s = 16`). -/
def H1 : Prop :=
  ∀ m : ℕ, m = 4 →
    let s := (2:ℤ)^m
    ∀ a b : ℤ, b < 2*s + a → 0 ≤ b → 0 ≤ 2*a + b → 2*a - b ≤ 12 →
      (2*a < b ∨ b < 4) → (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0) →
      (4*s + a, 2*s + b) ∈ gen (3 * 2^m) → (10*s + a, 8*s + b) ∈ gen (7 * 2^m)

/-- Inner-cone and tip-corner sector transfer for `m ≥ 5` (`s = 2^m ≥ 32`). -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    let s := (2:ℤ)^m
    ∀ a b : ℤ, b < 2*s + a → 0 ≤ b → 0 ≤ 2*a + b → 2*a - b ≤ 12 →
      (2*a < b ∨ b < 4) → (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0) →
      (4*s + a, 2*s + b) ∈ gen (3 * 2^m) → (10*s + a, 8*s + b) ∈ gen (7 * 2^m)

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm s p hp hlt a b hb h2ab hhi hinner hcut
  have hba : b < 2*s + a := by dsimp only [a, b]; omega
  have hp_eq : (4*s + a, 2*s + b) = p := by
    ext <;> dsimp only [a, b] <;> ring
  have hsh_eq : (10*s + a, 8*s + b) = p + (6*s, 6*s) := by
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add, a, b] <;> ring
  rw [← hsh_eq]
  rw [← hp_eq] at hp
  by_cases hm4 : m = 4
  · exact h1 m hm4 a b hba hb h2ab hhi hinner hcut hp
  · exact h2 m (by omega) a b hba hb h2ab hhi hinner hcut hp

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

section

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

theorem omaChildProof0 :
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

end

section

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388928

/-!
# Inner-cone and tip-corner sector transfer for `m >= 5`

Proves the pointwise sector equivalence
`(4*s + a, 2*s + b) in gen (2*2^m + u) <-> (10*s + a, 8*s + b) in gen (6*2^m + u)`
for all `m >= 5` (`s = 2^m`) and `u <= 2^m` across the admissible sector `V`
(`b < 2*s + a`, `0 <= b`, `0 <= 2*a + b`, `2*a - b <= 12`, `13 <= b or 0 < a or 2*a + b = 0`),
and specializes to `u = 2^m` (`3*2^m -> 7*2^m`).
-/

namespace KnightMismatch
open OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1

lemma reverse_step {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_new {t : ℕ} {c a : ℤ × ℤ}
    (hc : c ∈ gen (t+2) \ gen (t+1))
    (ha : a ∈ gen (t+1)) (hn : c ∈ nbrs a) :
    a ∈ gen (t+1) \ gen t := by
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro old
  have hca : a ∈ nbrs c := reverse_step hn
  have hu := one_nbr hc
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t+1))) := by
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hu
    have hab : a ∈ ({b} : Finset (ℤ × ℤ)) := by
      rw [← hb]
      exact Finset.mem_filter.mpr ⟨hca, ha⟩
    have e := Finset.mem_singleton.mp hab
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, gen_mono t hx2⟩
    · rw [hb, ← e]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hca,old⟩)
  have hv := (Finset.mem_sdiff.mp hc).2
  apply hv
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a,old,hn⟩, fun h => hv (gen_mono t h), by rw [he]; exact hu⟩


end KnightMismatch

namespace KnightBits

abbrev Cell := Int × Int
def steps : List Cell := [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]


open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Box (r : ℤ) (p : Cell) : Prop :=
  -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r

lemma widen {a b : ℤ} {p : Cell} (h : Box a p) (le : a ≤ b) : Box b p := by
  unfold Box at *
  omega

lemma offset {p : Cell} {r : ℤ} (h : Box r p) {a : Cell} (ha : a ∈ steps) :
    Box (r+2) (p+a) := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold Box at *
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

lemma adj (p : Cell) : (steps.map (p + ·)).toFinset = nbrs p := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, nbrs, Finset.mem_image, knight_mem,
    steps, List.mem_cons, List.not_mem_nil, or_false]

lemma birth_iff (t : ℕ) (p : Cell) : p ∈ gen (t+1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho|hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_,ho,hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a,hg,KnightMismatch.reverse_step hp⟩

lemma single (x i : ℕ) : (1 <<< x : ℕ).testBit i = true ↔ x = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

lemma extent {t : ℕ} {p : Cell} (hp : p ∈ gen t) : Box (2*(t : ℤ)) p := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    unfold Box
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · exact widen (ih hp) (by omega)
    rw [← adj, List.mem_toFinset, List.mem_map] at hn
    obtain ⟨b,hb,rfl⟩ := hn
    exact widen (offset (ih ha) hb) (by omega)


def tip (s : ℕ) : Cell := (2 * (s : ℤ), (s : ℤ))
def front (s : ℕ) := gen s \ gen (s-1)

lemma sum_bound {t : ℕ} {p : Cell} (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma tip_live (t : ℕ) : tip t ∈ gen t := by
  induction t with
  | zero => simp [tip, gen]
  | succ t ih =>
    apply (birth_iff _ _).mpr
    right
    apply Finset.card_eq_one.mpr
    refine ⟨tip t, ?_⟩
    ext p
    rw [Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      have he := extent hp
      have hs := sum_bound hp
      unfold Box at he
      rw [mem_nbrs'] at hn
      dsimp only [tip] at hn ⊢
      rcases hn with h|h|h|h|h|h|h|h <;> apply Prod.ext <;> omega
    · rintro rfl
      refine ⟨?_, ih⟩
      rw [mem_nbrs']
      dsimp only [tip]
      omega

lemma gen_le {u v : ℕ} (h : u ≤ v) : gen u ⊆ gen v := by
  induction v, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ v _ ih => exact Finset.Subset.trans ih (gen_mono v)


end KnightBits

/- Time zero is a genuine birth for the recurrence. The finite difference
   front 0 is empty because subtraction on naturals saturates. -/
namespace KnightBits
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Born (t : ℕ) (p : Cell) : Prop := p ∈ gen t ∧ ∀ u < t, p ∉ gen u

lemma born_zero {p : Cell} : Born 0 p ↔ p = (0,0) := by
  simp [Born, gen]

lemma born_front {t : ℕ} {p : Cell} (ht : 0 < t) : Born t p ↔ p ∈ front t := by
  unfold Born front
  rw [Finset.mem_sdiff]
  exact and_congr_right fun _ =>
    ⟨fun h => h _ (by omega), fun h u hu h' => h (gen_le (by omega : u ≤ t-1) h')⟩

lemma exists_born {t : ℕ} {p : Cell} (h : p ∈ gen t) : ∃ u ≤ t, Born u p := by
  induction t with
  | zero => exact ⟨0, le_rfl, h, fun u hu => by omega⟩
  | succ t ih =>
    by_cases h' : p ∈ gen t
    · obtain ⟨u,hu,hb⟩ := ih h'
      exact ⟨u,by omega,hb⟩
    · exact ⟨t+1, le_rfl, h, fun u hu h'' => h' (gen_le (by omega : u ≤ t) h'')⟩

lemma born_parent {t : ℕ} {p q : Cell} (h : Born (t+1) p) (hn : q ∈ nbrs p)
    (hq : q ∈ gen t) : Born t q := by
  cases t with
  | zero => exact ⟨hq,fun u hu => by omega⟩
  | succ t =>
    exact (born_front (by omega)).mpr
      (KnightMismatch.parent_new ((born_front (by omega)).mp h) hq
        (KnightMismatch.reverse_step hn))

lemma born_parity {t : ℕ} {p : Cell} (h : Born t p) :
    (p.1+p.2)%2 = (t:ℤ)%2 := by
  induction t generalizing p with
  | zero =>
    rw [born_zero] at h
    subst p
    decide
  | succ t ih =>
    have one := one_nbr (t := t) ((born_front (by omega)).mp h)
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
    have hh : q ∈ (nbrs p).filter (fun a => a ∈ gen t) := by rw [hq]; simp
    obtain ⟨hn,ha⟩ := Finset.mem_filter.mp hh
    have hp := ih (born_parent h hn ha)
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

end KnightBits

/- On the two fastest facets only the two extreme moves can contribute.
   Their exclusive-or rule gives the binary Pascal row. -/
namespace KnightPascal
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-- Every bit of the index `i` also occurs in the time `t`. -/
def Mask (t i : ℕ) : Prop := i &&& t = i

/-- Leading ordinate, measured from the positive extreme of the facet. -/
def Row (t : ℕ) (Y : ℤ) : Prop := ∃ i : ℕ, Mask t i ∧ Y = (t : ℤ) - 2 * i

lemma Mask.le {t i : ℕ} (h : Mask t i) : i ≤ t := by
  unfold Mask at h
  exact h ▸ (Nat.and_le_right (n := i) (m := t))

lemma mask_zero (t : ℕ) : Mask t 0 := by simp [Mask]
lemma mask_self (t : ℕ) : Mask t t := by simp [Mask]

/-- Split both integers at an arbitrary bit. -/
lemma mask_parts (n t i : ℕ) :
    Mask t i ↔ Mask (t % 2^n) (i % 2^n) ∧ Mask (t / 2^n) (i / 2^n) := by
  unfold Mask
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have h := Nat.mod_add_div (i &&& t) (2^n)
    rw [h₁, h₂, Nat.mod_add_div] at h
    exact h.symm

lemma mask_choose (t i : ℕ) : Mask t i ↔ t.choose i % 2 = 1 := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi, mask_zero]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := t) (k := i)
    change t.choose i % 2 = _ at h
    rw [mask_parts 1, pow_one, ih (i / 2) (by omega), h]
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
      rcases Nat.mod_two_eq_zero_or_one i with hj|hj <;>
      simp [ht, hj, Mask]

lemma row_index (t i : ℕ) : Row t (t - 2 * (i : ℤ)) ↔ Mask t i := by
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [show i = j by omega]
  · exact fun h => ⟨i,h,rfl⟩

lemma row_step (t : ℕ) (Y : ℤ) :
    Row (t+1) Y ↔ ¬ (Row t (Y-1) ↔ Row t (Y+1)) := by
  by_cases h : ∃ i : ℕ, Y = ((t+1 : ℕ) : ℤ) - 2 * i
  · obtain ⟨i, hi⟩ := h
    have hp : Y - 1 = (t : ℤ) - 2 * i := by omega
    rw [hp, row_index]
    cases i with
    | zero =>
      have hq : ¬ Row t (Y+1) := by rintro ⟨j,_,hj⟩; omega
      rw [hi, row_index]
      simp [mask_zero]
      simpa [hi] using hq
    | succ i =>
      have hq : Y + 1 = (t : ℤ) - 2 * i := by omega
      rw [hq, row_index, hi, row_index, mask_choose, mask_choose, mask_choose, Nat.choose_succ_succ, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (t.choose i) with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one (t.choose i.succ) with hb|hb <;>
        simp [ha, hb, Nat.succ_eq_add_one] at *
  · have hs : ¬ Row (t+1) Y := by rintro ⟨i,_,hi⟩; exact h ⟨i,hi⟩
    have hp : ¬ Row t (Y-1) := by rintro ⟨i,_,hi⟩; exact h ⟨i,by omega⟩
    have hq : ¬ Row t (Y+1) := by rintro ⟨i,_,hi⟩; exact h ⟨i+1,by omega⟩
    tauto

private lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl|rfl
      · exact ⟨hmem.2,h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2,hmem.2⟩
    exact hne (((hq a).mp ⟨ha,hab.1⟩).trans ((hq b).mp ⟨hb,hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha'|rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha,h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl|hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb,h₂⟩

lemma row_zero (Y : ℤ) : Row 0 Y ↔ Y = 0 := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := hi.le
    omega
  · rintro rfl
    exact ⟨0, mask_zero 0, by omega⟩

/-- The whole vertical leading column, with both signs of the ordinate. -/
theorem vertical {t : ℕ} {p : Cell} (h : p.1 = 2 * (t : ℤ)) :
    p ∈ gen t ↔ Row t p.2 := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 2, p.2 + 1)
    have old : p ∉ gen t := by
      intro hp
      have he := extent hp
      unfold Box at he
      omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have he := extent hg
      unfold Box at he
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step]

/-- The leading diagonal, using the coordinate difference as ordinate. -/
theorem diagonal {t : ℕ} {p : Cell} (h : p.1 + p.2 = 3 * (t : ℤ)) :
    p ∈ gen t ↔ Row t (p.1 - p.2) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 1, p.2 - 2)
    have old : p ∉ gen t := by intro hp; have := sum_bound hp; omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have := sum_bound hg
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step,
      show a.1 - a.2 = p.1 - p.2 - 1 by dsimp only [a]; omega,
      show b.1 - b.2 = p.1 - p.2 + 1 by dsimp only [b]; omega]

lemma Row.bounds {t : ℕ} {Y : ℤ} (h : Row t Y) : -(t : ℤ) ≤ Y ∧ Y ≤ (t : ℤ) := by
  obtain ⟨i, hi, _⟩ := h
  have := hi.le
  omega

lemma row_neg (t : ℕ) (Y : ℤ) : Row t (-Y) ↔ Row t Y := by
  rw [← vertical (p := (2 * (t : ℤ), -Y)) rfl,
      ← vertical (p := (2 * (t : ℤ), Y)) rfl, gen_ny]

lemma row_one (Y : ℤ) : Row 1 Y ↔ Y = 1 ∨ Y = -1 := by
  rw [row_step, row_zero, row_zero]
  omega

lemma mask_low {n t i : ℕ} (hi : i < 2^n) : Mask t i ↔ Mask (t % 2^n) i := by
  rw [mask_parts n, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, and_iff_left (mask_zero _)]

lemma mask_periodic {n t t' i : ℕ} (hi : i < 2^n) (h : t % 2^n = t' % 2^n) :
    Mask t i ↔ Mask t' i := by
  rw [mask_low hi, h, ← mask_low hi]

lemma mask_block {n b j : ℕ} (hb : b < 2^n) (hj : j < 2^n) (a i : ℕ) :
    Mask (2^n * a + b) (2^n * i + j) ↔ Mask b j ∧ Mask a i := by
  have h : 0 < (2 : ℕ)^n := by positivity
  rw [mask_parts n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hj, Nat.mul_add_div h, Nat.mul_add_div h, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hj, add_zero, add_zero]

/-- Factor a Pascal row at an arbitrary binary boundary. -/
lemma row_block {n b : ℕ} (hb : b < 2^n) (a : ℕ) (Y : ℤ) :
    Row (2^n * a + b) Y ↔ ∃ Z : ℤ, Row a Z ∧ Row b (Y - 2^n * Z) := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 2^n ∧ k = 2^n * i + j :=
      ⟨k / 2^n, k % 2^n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod k _).symm⟩
    obtain ⟨hl,hh⟩ := (mask_block hb hj a i).mp hk
    refine ⟨(a : ℤ) - 2 * i, ⟨i,hh,rfl⟩, j,hl,?_⟩
    push_cast
    ring
  · rintro ⟨Z,⟨i,hi,rfl⟩,j,hj,he⟩
    refine ⟨2^n * i + j, (mask_block hb (hj.le.trans_lt hb) a i).mpr ⟨hj,hi⟩,?_⟩
    push_cast
    linear_combination he

theorem row_mul (n t : ℕ) (Y : ℤ) :
    Row (2^n * t) Y ↔ ∃ Z : ℤ, Row t Z ∧ Y = 2^n * Z := by
  simpa only [add_zero, row_zero, sub_eq_zero] using
    row_block (show 0 < (2 : ℕ)^n by positivity) t Y

theorem row_split {n t : ℕ} (ht : t < 2^n) (Y : ℤ) :
    Row (2^n + t) Y ↔ Row t (Y - (2 : ℤ)^n) ∨ Row t (Y + (2 : ℤ)^n) := by
  simpa [row_one, or_and_right, exists_or] using row_block ht 1 Y

theorem row_pow (n : ℕ) (Y : ℤ) :
    Row (2^n) Y ↔ Y = (2 : ℤ)^n ∨ Y = -(2 : ℤ)^n := by
  simpa [row_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    row_split (show 0 < (2 : ℕ)^n by positivity) Y

lemma mask_full (n i : ℕ) : Mask (2^n - 1) i ↔ i < 2^n := by
  constructor
  · intro h
    have := h.le
    have : 0 < (2 : ℕ)^n := by positivity
    omega
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow

theorem row_full (n : ℕ) (Y : ℤ) :
    Row (2^n - 1) Y ↔ -((2 : ℤ)^n - 1) ≤ Y ∧ Y ≤ (2 : ℤ)^n - 1 ∧
      Y % 2 = ((2 : ℤ)^n - 1) % 2 := by
  have hp : 1 ≤ (2 : ℕ)^n := Nat.one_le_two_pow
  have hc : ((2^n - 1 : ℕ) : ℤ) = (2 : ℤ)^n - 1 := by
    rw [Nat.cast_sub hp]
    push_cast
    rfl
  constructor
  · intro h
    have := h.bounds
    obtain ⟨i,_,he⟩ := h
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(((2 : ℤ)^n - 1 - Y) / 2).toNat, (mask_full _ _).mpr ?_, ?_⟩ <;> omega

/-- At a dyadic multiple the leading points occupy a single lattice of
    spacing twice the period. -/
theorem row_sparse {n t : ℕ} {Y : ℤ} (ht : 2^n ∣ t) (h : Row t Y) :
    ∃ j : ℕ, Y = (t : ℤ) - 2 * (2 : ℤ)^n * j := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨Z,⟨j,_,rfl⟩,rfl⟩ := (row_mul n a Y).mp h
  refine ⟨j,?_⟩
  push_cast
  ring


end KnightPascal

namespace KnightStrip
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1 KnightPascal

def L (c : ℕ) (p : Cell) : ℤ := if c = 1 then p.1 else p.1 + p.2
def Y (c : ℕ) (p : Cell) : ℤ := if c = 1 then p.2 else p.1 - p.2
def gap (c : ℕ) (p : Cell) : ℕ := ((1 + (c : ℤ) + L c p) / c).toNat
def lag (c : ℕ) : ℕ := if c = 1 then 4 else 3
def width (base : Bool) (i : ℕ) : ℕ :=
  if base then 7 else if i < 8 then 2 else if i < 16 then 5 else 7

abbrev Band := List ℕ
def get (b : Band) (d : ℕ) : ℕ := b[d]?.getD 0
def prior (b : Band) (d h : ℕ) : ℕ := if h ≤ d then get b (d-h) else 0
def slide (b : ℕ) (dy : ℤ) : ℕ := if 0 ≤ dy then b >>> dy.toNat else b <<< (-dy).toNat
def tally (c : ℕ) (b : Band) (d : ℕ) : List Cell → ℕ × ℕ
  | [] => (0,0)
  | a::l =>
    let v := slide (prior b d (gap c a)) (Y c a)
    let r := tally c b d l
    (v ||| r.1, (v ||| r.2) ^^^ (v &&& r.1))

def rule (c : ℕ) (old b : Band) (w d : ℕ) : ℕ :=
   prior old d (lag c) ||| (if d ≤ w then (tally c b d steps).2 else 0)

def run (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band
  | 0 => ([], [seed])
  | i+1 =>
    let u := run c base seed i
    (u.2, (List.range 8).map (rule c u.1 u.2 (width base i)))

def newborn (c : ℕ) (base : Bool) (seed i d : ℕ) : ℕ :=
  let u := run c base seed i
  (tally c u.2 d steps).2 ^^^ ((tally c u.2 d steps).2 &&& prior u.1 d (lag c))


def spread (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread mask k ||| (if mask.testBit k then 1 <<< (64 + 16*k) else 0)

/-- The two fastest directions move by v = 1+c. Only cells of the
    appropriate parity are read from an occupancy band. -/
def Site (c t d : ℕ) (p : Cell) : Prop :=
  L c p = ((1+c : ℕ) : ℤ) * t - (c:ℤ) * d ∧ (p.1+p.2)%2 = (t:ℤ)%2

def Clear (c t : ℕ) : Prop :=
  ∀ ⦃p : Cell⦄, Born t p →
    L c p = ((1+c : ℕ) : ℤ)*t ∨ L c p < ((1+c : ℕ) : ℤ)*t - 7*(c:ℤ)

def Ready (c a : ℕ) (base : Bool) : Prop :=
  (base = true → a = 0) ∧
  (base = false → Clear c a ∧ Clear c (a+8) ∧ Clear c (a+16))

def Reach (c i d : ℕ) (p : Cell) (lo hi : ℤ) : Prop :=
  lo + ((i + c*d : ℕ) : ℤ) ≤ Y c p ∧ Y c p + ((i + c*d : ℕ) : ℤ) ≤ hi

def Seed (a seed : ℕ) (o lo hi : ℤ) : Prop :=
  o ≤ lo ∧ ∀ y : ℤ, lo ≤ y → y ≤ hi →
    ((seed.testBit (y-o).toNat = true) ↔ Row a y)

def Match (c a seed : ℕ) (base : Bool) (o lo hi : ℤ) (i : ℕ) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃p : Cell⦄, d ≤ width base i → Site c (a+i) d p → Reach c i d p lo hi →
    ((get (run c base seed i).2 d).testBit (Y c p-o).toNat = true ↔ p ∈ gen (a+i))

lemma speed {c t : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (hp : p ∈ gen t) :
    L c p ≤ ((1+c : ℕ) : ℤ)*t := by
  rcases hc with rfl|rfl
  · have := extent hp
    unfold Box at this
    simp [L]
    omega
  · simpa [L] using sum_bound hp

lemma clear_site {c t d : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (h : Clear c t)
    (hp : Site c t d p) (hd : 0 < d) (hw : d ≤ 7) : ¬ Born t p := by
  intro hb
  have := h hb
  unfold Site at hp
  rcases hc with rfl|rfl <;> omega

lemma lead {c t : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (h : Site c t 0 p) :
    p ∈ gen t ↔ Row t (Y c p) := by
  rcases hc with rfl|rfl
  · apply vertical
    simpa [L] using h.1
  · apply diagonal
    simpa [L] using h.1

lemma no_old {c t d : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (hp : Site c (t+1) d p)
    (hd : d < lag c) : p ∉ gen t := by
  intro h
  obtain ⟨u,hu,hb⟩ := exists_born h
  have he := born_parity hb
  have hs := speed hc hb.1
  unfold Site at hp
  rcases hc with rfl|rfl <;> simp [lag] at hd <;> omega

lemma born_at_start {c a d : ℕ} {base : Bool} (hc : c = 1 ∨ c = 2)
    (hr : Ready c a base) {p : Cell} (hp : Site c a d p) (hd : d ≤ width base 0)
    (h : p ∈ gen a) : Born a p := by
  cases a with
  | zero => exact ⟨h,by intros; omega⟩
  | succ a =>
    rw [born_front (by omega), front, Finset.mem_sdiff, Nat.add_sub_cancel]
    refine ⟨h,no_old hc hp ?_⟩
    have hb : base = false := by cases base; rfl; have := hr.1 rfl; omega
    rcases hc with rfl|rfl <;> simp [hb,width,lag] at hd ⊢ <;> omega

lemma get_nil (d : ℕ) : get [] d = 0 := by simp [get]

lemma initial_match {c a seed : ℕ} {base : Bool} {o lo hi : ℤ}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi) :
    Match c a seed base o lo hi 0 := by
  intro d p hd hp hw
  cases d with
  | zero =>
    simp only [run, get, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
    simp only [Reach, mul_zero, add_zero, Nat.cast_zero] at hw
    exact (hs.2 _ hw.1 hw.2).trans (lead hc hp).symm
  | succ d =>
    simp only [run, get, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro h
    have hb := born_at_start hc hr hp hd h
    cases base with
    | true =>
      obtain rfl := hr.1 rfl
      rw [born_zero] at hb
      subst p
      unfold Site at hp
      rcases hc with rfl|rfl <;> simp [L] at hp <;> omega
    | false =>
      exact clear_site hc (hr.2 rfl).1 hp (by omega) (by simp [width] at hd; omega) hb

lemma width_bound (base : Bool) (i : ℕ) : width base i ≤ 7 := by
  unfold width
  split_ifs <;> omega

lemma width_mono (base : Bool) (i : ℕ) : width base i ≤ width base (i+1) := by
  unfold width
  split_ifs <;> omega

lemma lag_width (c : ℕ) (base : Bool) (i : ℕ) :
    width base (i+2) ≤ width base i + lag c := by
  unfold width lag
  split_ifs <;> omega

lemma prior_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hd : d ≤ width base (i+1))
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : ∀ j < i, Match c a seed base o lo hi j) :
    (prior (run c base seed i).1 d (lag c)).testBit (Y c p-o).toNat = true ↔
      p ∈ gen (a+i) := by
  by_cases hl : lag c ≤ d
  · cases i with
    | zero =>
      have hb : base = true := by
        cases base
        · rcases hc with rfl|rfl <;> simp [width, lag] at hd hl <;> omega
        · rfl
      obtain rfl := hr.1 hb
      simp only [run, prior, hl, if_true, get_nil, Nat.zero_testBit,
        Bool.false_eq_true, false_iff, Nat.add_zero]
      intro h
      rw [gen, Finset.mem_singleton] at h
      subst p
      unfold Site at hp
      omega
    | succ j =>
      have hpar : p ∈ gen (a+j+1) ↔ p ∈ gen (a+j) := by
        refine ⟨fun h => ?_, fun h => gen_mono _ h⟩
        by_contra bad
        have hb : Born (a+j+1) p :=
          (born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨h,bad⟩)
        have := born_parity hb
        unfold Site at hp
        omega
      have hd' : d-lag c ≤ width base j := by
        change d ≤ width base (j+2) at hd
        have := lag_width c base j
        omega
      have hp' : Site c (a+j) (d-lag c) p := by
        unfold Site at hp ⊢
        rcases hc with rfl|rfl <;> simp [lag] at hl ⊢ <;> omega
      have hw' : Reach c j (d-lag c) p lo hi := by
        unfold Reach at hw ⊢
        rcases hc with rfl|rfl <;> omega
      rw [prior, if_pos hl, run]
      exact (ih j (by omega) hd' hp' hw').trans hpar.symm
  · rw [prior, if_neg hl, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    exact no_old hc hp (by omega)

lemma movement {c : ℕ} (hc : c = 1 ∨ c = 2) {m : Cell} (hm : m ∈ steps) :
    ((1+c : ℕ) : ℤ) + L c m = (c : ℤ)*gap c m ∧
    -1 - (c : ℤ)*gap c m ≤ Y c m ∧ Y c m ≤ 1 + (c : ℤ)*gap c m ∧
    (m.1 + m.2) % 2 = 1 := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hc with rfl|rfl <;>
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma L_add (c : ℕ) (p m : Cell) : L c (p+m) = L c p + L c m := by
  simp only [L, Prod.fst_add, Prod.snd_add]
  split <;> ring

lemma Y_add (c : ℕ) (p m : Cell) : Y c (p+m) = Y c p + Y c m := by
  simp only [Y, Prod.fst_add, Prod.snd_add]
  split <;> ring

lemma slide_bit (b : ℕ) (dy x : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ x+dy) :
    (slide b dy).testBit x.toNat = b.testBit (x+dy).toNat := by
  unfold slide
  split
  · rw [Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : (-dy).toNat ≤ x.toNat),
      Bool.true_and]
    congr 1
    omega

lemma step_slot {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p m : Cell}
    (hc : c = 1 ∨ c = 2) (ho : o ≤ lo) (hd : d ≤ width base i)
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : Match c a seed base o lo hi i) (hm : m ∈ steps) :
    (slide (prior (run c base seed i).2 d (gap c m)) (Y c m)).testBit (Y c p-o).toNat = true ↔
      p + m ∈ gen (a+i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := movement hc hm
  by_cases h : gap c m ≤ d
  · have hp' : Site c (a+i) (d-gap c m) (p+m) := by
      unfold Site at hp ⊢
      rw [L_add, Prod.fst_add, Prod.snd_add]
      rcases hc with rfl|rfl <;> omega
    have hw' : Reach c i (d-gap c m) (p+m) lo hi := by
      unfold Reach at hw ⊢
      rw [Y_add]
      rcases hc with rfl|rfl <;> omega
    have h0 : 0 ≤ Y c p - o := by unfold Reach at hw; omega
    have h1 : 0 ≤ Y c p - o + Y c m := by
      unfold Reach at hw'
      rw [Y_add] at hw'
      omega
    rw [prior, if_pos h, slide_bit _ _ _ h0 h1,
      show Y c p - o + Y c m = Y c (p+m)-o by rw [Y_add]; ring]
    exact ih (by omega) hp' hw'
  · rw [prior, if_neg h, show slide 0 (Y c m) = 0 by unfold slide; split <;> simp,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro hx
    have hs := speed hc hx
    rw [L_add] at hs
    unfold Site at hp
    rcases hc with rfl|rfl <;> omega

lemma tally_ok (c : ℕ) (b : Band) (d i : ℕ) (ls : List Cell) :
    let k := (ls.filter fun m => (slide (prior b d (gap c m)) (Y c m)).testBit i).length
    ((tally c b d ls).1.testBit i = true ↔ 0 < k) ∧
    ((tally c b d ls).2.testBit i = true ↔ k = 1) := by
  induction ls with
  | nil => simp [tally]
  | cons m l ih =>
    simp only [tally, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, List.filter_cons]
    dsimp only at ih
    cases ha : (slide (prior b d (gap c m)) (Y c m)).testBit i
    · simpa using ih
    · simpa using not_congr ih.1

lemma hits_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (ho : o ≤ lo) (hd : d ≤ width base i)
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : Match c a seed base o lo hi i) :
    (tally c (run c base seed i).2 d steps).2.testBit (Y c p-o).toNat = true ↔
      ((nbrs p).filter (fun q => q ∈ gen (a+i))).card = 1 := by
  have hn : (steps.map (p + ·)).Nodup :=
    List.Nodup.map (add_right_injective p) (show steps.Nodup by decide)
  have he : ((steps.map (p + ·)).filter fun q => decide (q ∈ gen (a+i))).toFinset =
      (nbrs p).filter (fun q => q ∈ gen (a+i)) := by
    rw [List.toFinset_filter, adj]
    simp
  rw [← he, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map,
    (tally_ok _ _ _ _ _).2]
  apply Iff.of_eq
  congr 2
  apply List.filter_congr
  intro m hm
  apply Bool.eq_iff_iff.mpr
  simpa using step_slot hc ho hd hp hw ih hm

lemma access_rule (c seed i d : ℕ) (base : Bool) (hd : d < 8) :
    get (run c base seed (i+1)).2 d =
      rule c (run c base seed i).1 (run c base seed i).2 (width base i) d := by
  simp [get,run,hd]


lemma opening {c a i d : ℕ} {base : Bool} (hr : Ready c a base)
    (hd : d ≤ width base (i+1)) (hx : ¬ d ≤ width base i) :
    Clear c (a+i+1) ∧ 0 < d := by
  cases base
  · obtain ⟨_,h₈,h₁₆⟩ := hr.2 rfl
    simp only [width, Bool.false_eq_true, if_false] at hd hx
    have hi : (i = 7 ∨ i = 15) ∧ 0 < d := by split_ifs at hd hx <;> omega
    rcases hi with ⟨rfl|rfl,hpos⟩
    · exact ⟨h₈,hpos⟩
    · exact ⟨h₁₆,hpos⟩
  · exact (hx hd).elim

/-- Every readable band is the restriction of the actual occupied board.
    A newly admitted depth keeps the old occupants carried from lag two. -/
theorem match_all {c a seed : ℕ} {base : Bool} {o lo hi : ℤ}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi) (k : ℕ) :
    Match c a seed base o lo hi k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact initial_match hc hr hs
    | succ i =>
      intro d p hd hp hw
      have h7 := hd.trans (width_bound _ _)
      have h0 := prior_ok hc hr hd hp hw
        (fun j hj => ih j (by omega))
      rw [access_rule _ _ _ _ _ (by omega), rule]
      by_cases hx : d ≤ width base i
      · rw [if_pos hx, Nat.testBit_or, Bool.or_eq_true, h0,
          hits_ok hc hs.1 hx hp hw (ih i (by omega))]
        exact (birth_iff _ _).symm
      · rw [if_neg hx, Nat.or_zero, h0]
        refine ⟨fun h => gen_mono _ h, fun h => ?_⟩
        by_contra hn
        obtain ⟨hr',hpos⟩ := opening hr hd hx
        exact clear_site hc hr' hp hpos h7
          ((born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨h,hn⟩))

lemma erase_bit (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ y ≠ true := by
  cases x <;> cases y <;> decide

/-- Pointwise correctness of the birth mask, with the exact local radius. -/
theorem newborn_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi)
    (hd : d ≤ width base i) (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi) :
    (newborn c base seed i d).testBit (Y c p-o).toNat = true ↔ Born (a+i+1) p := by
  have h0 := prior_ok hc hr (hd.trans (width_mono _ _)) hp hw
    (fun j _ => match_all hc hr hs j)
  have h1 := hits_ok hc hs.1 hd hp hw (match_all hc hr hs i)
  simp only [newborn, Nat.testBit_xor, Nat.testBit_and, erase_bit, h1, ne_eq, h0,
    born_front (by omega : 0 < a + i + 1), front, Finset.mem_sdiff, Nat.add_sub_cancel]
  rw [birth_iff]
  exact ⟨fun h => ⟨Or.inr h.1,h.2⟩,fun h => ⟨h.1.resolve_left h.2,h.2⟩⟩


lemma ready_zero (c : ℕ) : Ready c 0 true := by simp [Ready]

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack f k ||| (if f k then 1 <<< k else 0)

lemma single_ite (b : Bool) (k i : ℕ) :
    (if b then (1 : ℕ) <<< k else 0).testBit i = true ↔ b = true ∧ i = k := by
  cases b
  · simp
  · simp only [if_true, true_and]
    exact (KnightBits.single k i).trans eq_comm

lemma pack_ok (f : ℕ → Bool) (k i : ℕ) :
    (pack f k).testBit i = true ↔ i < k ∧ f i = true := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, ih]
    rw [single_ite]
    by_cases h : i = k
    · subst i
      simp
    · simp only [h, and_false, or_false, show i < k+1 ↔ i < k by omega]

lemma pack_lt (f : ℕ → Bool) (k : ℕ) : pack f k < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have hi' := (pack_ok f k i).mp (by simpa using h)
  omega

lemma spread_ok (m k i : ℕ) :
    (spread m k).testBit i = true ↔
      ∃ j : ℕ, j < k ∧ m.testBit j = true ∧ i = 64 + 16*j := by
  induction k with
  | zero => simp [spread]
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, ih]
    rw [single_ite]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with h'|rfl
      · exact Or.inl ⟨j,h',h⟩
      · exact Or.inr h

/-- Every interval of diameter at most 79 in a leading row at a multiple of
    eight is represented by five bits. -/
lemma sparse_window {a : ℕ} (ha : 8 ∣ a) {lo hi : ℤ} (h : hi-lo ≤ 79) :
    ∃ (m : Fin 32) (o : ℤ), Seed a (spread m 5) o lo hi := by
  classical
  let z := lo + ((a : ℤ)-lo)%16
  let f (j : ℕ) := decide (Row a (z+16*j))
  refine ⟨⟨pack f 5,pack_lt _ _⟩, z-64, by unfold z; omega, ?_⟩
  intro y hy hy'
  simp only [spread_ok, pack_ok, f, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,⟨_,hr⟩,he⟩
    have hyz : y = z + 16*j := by omega
    rwa [hyz]
  · intro hr
    obtain ⟨i,hi⟩ := row_sparse (n := 3) ha hr
    norm_num at hi
    refine ⟨((y-z) / 16).toNat, ?_, ⟨?_,?_⟩, ?_⟩
    · unfold z
      omega
    · unfold z
      omega
    · have he : z + 16 * (((y-z)/16).toNat : ℤ) = y := by unfold z; omega
      rwa [he]
    · unfold z
      omega


def addMask : ℕ → ℕ × ℕ → ℕ × ℕ
  | v, (r1, r2) => (v ||| r1, (v ||| r2) ^^^ (v &&& r1))

def tallyFast (c : ℕ) (b : Band) (d : ℕ) : ℕ :=
  if c = 1 then
    let b0 := prior b d 0
    let b1 := prior b d 1
    let b3 := prior b d 3
    let b4 := prior b d 4
    (addMask (b3 >>> 2) (addMask (b4 >>> 1) (addMask (b1 >>> 2) (addMask (b0 >>> 1)
      (addMask (b3 <<< 2) (addMask (b4 <<< 1) (addMask (b1 <<< 2)
        (addMask (b0 <<< 1) (0, 0))))))))).2
  else
    let b0 := prior b d 0
    let b1 := prior b d 1
    let b2 := prior b d 2
    let b3 := prior b d 3
    (addMask (b3 <<< 1) (addMask (b3 >>> 1) (addMask (b2 <<< 3) (addMask (b1 <<< 3)
      (addMask (b1 >>> 3) (addMask (b2 >>> 3) (addMask (b0 >>> 1)
        (addMask (b0 <<< 1) (0, 0))))))))).2

lemma tallyFast_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (b : Band) (d : ℕ) :
    tallyFast c b d = (tally c b d steps).2 := by
  rcases hc with rfl | rfl <;> rfl

def stepBand (c w : ℕ) (old cur : Band) : Band :=
  let f d := prior old d (lag c) ||| (if d ≤ w then tallyFast c cur d else 0)
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]

lemma stepBand_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (w : ℕ) (old cur : Band) :
    stepBand c w old cur = (List.range 8).map (rule c old cur w) := by
  simp only [stepBand, tallyFast_eq hc]
  rfl

def runFast (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band
  | 0 => ([], [seed])
  | i + 1 =>
    match runFast c base seed i with
    | (old, cur) => (cur, stepBand c (width base i) old cur)

lemma runFast_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (base : Bool) (seed : ℕ) (i : ℕ) :
    runFast c base seed i = run c base seed i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [runFast, run, ih, stepBand_eq hc]

def runTraceAux (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band × List Band
  | 0 => ([], [seed], [[seed]])
  | i + 1 =>
    match runTraceAux c base seed i with
    | (old, cur, acc) =>
      let nxt := stepBand c (width base i) old cur
      (cur, nxt, nxt :: acc)

lemma runTraceAux_fst_snd {c : ℕ} (hc : c = 1 ∨ c = 2) (base : Bool) (seed : ℕ) (n : ℕ) :
    (runTraceAux c base seed n).1 = (run c base seed n).1 ∧
    (runTraceAux c base seed n).2.1 = (run c base seed n).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [runTraceAux, run, ih.1, ih.2, stepBand_eq hc, and_self]

lemma runTraceAux_get {c : ℕ} (hc : c = 1 ∨ c = 2) (base : Bool) (seed : ℕ) (n k : ℕ)
    (hk : k ≤ n) :
    ((runTraceAux c base seed n).2.2[n - k]?.getD []) = (run c base seed k).2 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    have hfs := runTraceAux_fst_snd hc base seed n
    by_cases hkn : k = n + 1
    · subst hkn
      simp only [Nat.sub_self, runTraceAux, List.getElem?_cons_zero, Option.getD_some,
        run, hfs.1, hfs.2, stepBand_eq hc]
    · have hle : k ≤ n := by omega
      rw [show n + 1 - k = (n - k) + 1 by omega]
      simpa only [runTraceAux, List.getElem?_cons_succ] using ih hle

def newbornFast (c : ℕ) (old cur : Band) (d : ℕ) : ℕ :=
  let t := tallyFast c cur d
  t ^^^ (t &&& prior old d (lag c))

def checkBandZero (c : ℕ) (base : Bool) (seed i : ℕ) : Bool :=
  match runFast c base seed i with
  | (old, cur) => (List.range 7).all fun k => newbornFast c old cur (k + 1) == 0

lemma checkBandZero_ok {c : ℕ} (hc : c = 1 ∨ c = 2) {base : Bool} {seed i : ℕ}
    (h : checkBandZero c base seed i = true) (k : Fin 7) :
    newborn c base seed i (k.val + 1) = 0 := by
  unfold checkBandZero at h
  rw [runFast_eq hc] at h
  have hk := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  rw [beq_iff_eq] at hk
  simpa only [newborn, newbornFast, tallyFast_eq hc] using hk

private lemma check_v0 : ([0,1,2,3,4,5,6,7] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel
private lemma check_v1 : ([8,9,10,11,12,13,14,15] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel
private lemma check_v2 : ([16,17,18,19,20,21,22,23] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel
private lemma check_v3 : ([24,25,26,27,28,29,30,31] : List ℕ).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by decide +kernel

private lemma check_v_all : (List.range 32).all (fun m => checkBandZero 1 false (spread m 5) 23) = true := by
  have h : List.range 32 = [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++
      [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] := by decide
  rw [h]
  simp only [List.all_append, check_v0, check_v1, check_v2, check_v3, Bool.and_self]

theorem check_vertical : ∀ m : Fin 32, ∀ k : Fin 7,
    newborn 1 false (spread m 5) 23 (k.val+1) = 0 := by
  intro m k
  exact checkBandZero_ok (Or.inl rfl)
    (List.all_eq_true.mp check_v_all m.val (List.mem_range.mpr m.isLt)) k

private lemma check_d0 : ([0,1,2,3,4,5,6,7] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel
private lemma check_d1 : ([8,9,10,11,12,13,14,15] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel
private lemma check_d2 : ([16,17,18,19,20,21,22,23] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel
private lemma check_d3 : ([24,25,26,27,28,29,30,31] : List ℕ).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by decide +kernel

private lemma check_d_all : (List.range 32).all (fun m => checkBandZero 2 false (spread m 5) 23) = true := by
  have h : List.range 32 = [0,1,2,3,4,5,6,7] ++ [8,9,10,11,12,13,14,15] ++
      [16,17,18,19,20,21,22,23] ++ [24,25,26,27,28,29,30,31] := by decide
  rw [h]
  simp only [List.all_append, check_d0, check_d1, check_d2, check_d3, Bool.and_self]

theorem check_diagonal : ∀ m : Fin 32, ∀ k : Fin 7,
    newborn 2 false (spread m 5) 23 (k.val+1) = 0 := by
  intro m k
  exact checkBandZero_ok (Or.inr rfl)
    (List.all_eq_true.mp check_d_all m.val (List.mem_range.mpr m.isLt)) k

private lemma check_z1 : checkBandZero 1 true (1 <<< 128) 7 = true := by decide +kernel
private lemma check_z2 : checkBandZero 2 true (1 <<< 128) 7 = true := by decide +kernel
private lemma check_z3 : checkBandZero 1 true (1 <<< 128) 15 = true := by decide +kernel
private lemma check_z4 : checkBandZero 2 true (1 <<< 128) 15 = true := by decide +kernel

theorem check_zero : ∀ k : Fin 7,
    newborn 1 true (1 <<< 128) 7 (k.val+1) = 0 ∧
    newborn 2 true (1 <<< 128) 7 (k.val+1) = 0 ∧
    newborn 1 true (1 <<< 128) 15 (k.val+1) = 0 ∧
    newborn 2 true (1 <<< 128) 15 (k.val+1) = 0 := fun k =>
  ⟨checkBandZero_ok (Or.inl rfl) check_z1 k,
   checkBandZero_ok (Or.inr rfl) check_z2 k,
   checkBandZero_ok (Or.inl rfl) check_z3 k,
   checkBandZero_ok (Or.inr rfl) check_z4 k⟩


lemma clear_of_sites {c t : ℕ} (hc : c = 1 ∨ c = 2)
    (h : ∀ ⦃p : Cell⦄ (d : ℕ), 0 < d → d ≤ 7 → Site c t d p → ¬ Born t p) :
    Clear c t := by
  intro p hp
  have hs := speed hc hp.1
  have he := born_parity hp
  by_contra bad
  rcases hc with rfl|rfl
  · apply h (p := p) (2 * (t : ℤ) - L 1 p).toNat _ _ _ hp <;> first | omega | unfold Site; omega
  · apply h (p := p) ((3 * (t : ℤ) - L 2 p)/2).toNat _ _ _ hp <;>
      simp only [Site, L, show (2 : ℕ) ≠ 1 by decide, if_false] at hs bad ⊢ <;> omega

lemma origin_seed (hi : ℤ) : Seed 0 (1 <<< 128) (-128) (-128) hi := by
  refine ⟨le_rfl,?_⟩
  intro y hy hy'
  rw [single, row_zero]
  omega

lemma clear_base {c i : ℕ} (hc : c = 1 ∨ c = 2) (hi : i = 7 ∨ i = 15) :
    Clear c (i+1) := by
  apply clear_of_sites hc
  intro p d hd hd' hp hb
  have hw : Reach c (i+1) d p (-128) 128 := by
    have he := extent hb.1
    unfold Box at he
    unfold Reach
    rcases hc with rfl|rfl <;> simp [Y] <;> omega
  have ht : Site c (0+i+1) d p := by simpa using hp
  have hbit := (newborn_ok hc (ready_zero c) (origin_seed 128) hd' ht hw).mpr
    (by simpa using hb)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d-1, by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check_zero ⟨k,by omega⟩
  rcases hc with rfl|rfl <;> rcases hi with rfl|rfl <;>
    simp only [h₁,h₂,h₃,h₄,Nat.zero_testBit,Bool.false_eq_true] at hbit

lemma clear_step {c a : ℕ} (hc : c = 1 ∨ c = 2) (ha : 8 ∣ a)
    (hr : Ready c a false) : Clear c (a+24) := by
  apply clear_of_sites hc
  intro p d hd hd' hp hb
  obtain ⟨m,o,hs⟩ := sparse_window ha
    (lo := Y c p - 38) (hi := Y c p + 38) (by omega)
  have hw : Reach c (23+1) d p (Y c p - 38) (Y c p + 38) := by
    unfold Reach
    rcases hc with rfl|rfl <;> omega
  have hbit := (newborn_ok (i := 23) hc hr hs hd' hp hw).mpr hb
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d-1,by omega⟩
  have h0 : newborn c false (spread m 5) 23 (k+1) = 0 := by
    rcases hc with rfl|rfl
    · exact check_vertical m ⟨k,by omega⟩
    · exact check_diagonal m ⟨k,by omega⟩
  rw [h0, Nat.zero_testBit] at hbit
  contradiction

/-- All positive depths through seven are empty of births at every
    multiple of eight. There is no assumption of a full-board reset. -/
theorem clear {c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : 8 ∣ t) : Clear c t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 0
    · subst t
      intro p hp
      rw [born_zero] at hp
      subst p
      left
      simp [L]
    by_cases h8 : t = 8
    · subst t
      exact clear_base (i := 7) hc (Or.inl rfl)
    by_cases h16 : t = 16
    · subst t
      exact clear_base (i := 15) hc (Or.inr rfl)
    obtain ⟨a,rfl⟩ : ∃ a, t = a+24 := ⟨t-24,by omega⟩
    apply clear_step hc (by omega)
    refine ⟨by simp, fun _ => ?_⟩
    exact ⟨ih a (by omega) (by omega), ih (a+8) (by omega) (by omega),
      ih (a+16) (by omega) (by omega)⟩

theorem ready {c a : ℕ} (hc : c = 1 ∨ c = 2) (ha : 8 ∣ a) : Ready c a false :=
  ⟨by simp, fun _ => ⟨clear hc ha,clear hc (by omega),clear hc (by omega)⟩⟩

end KnightStrip

/- The old diagonal blocks the interior of the next three layers.
   The two extremal births then give a lower bound on the distance
   from the diagonal throughout the interval before collision. -/
namespace KnightGap
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightPascal OMA.S_oeis_a322051

private lemma scale {n : ℕ} (hn : 5 ≤ n) : 32 ≤ (2:ℕ)^n :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn

private lemma on_facet {n : ℕ} (hn : 5 ≤ n) (p : Cell)
    (h : p.1+p.2 = 3*((2^n:ℕ):ℤ) - 3)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) :
    p ∈ gen (2^n-1) := by
  have hs := scale hn
  rw [diagonal (by omega), row_full]
  rw [abs_le] at hd
  have he : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by push_cast; rfl
  omega

private lemma old_neighbor {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    {p q : Cell} (hp : p ∈ front (s+t))
    (hq : q ∈ gen (s-1)) (ha : q ∈ nbrs p) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
  have hb : Born (s+k+1) p := (born_front (by omega)).mpr hp
  have hc := born_parent hb ha (gen_le (by omega) hq)
  exact hc.2 _ (by omega) hq

theorem no_low {n : ℕ} (hn : 5 ≤ n) (t : ℕ) (ht : 0 < t)
    (p : Cell) (hp : p ∈ front (2^n+t))
    (h₁ : 3*((2^n:ℕ):ℤ)-4 ≤ p.1+p.2) (h₂ : p.1+p.2 ≤ 3*((2^n:ℕ):ℤ)-2)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) : False := by
  have hs := scale hn
  by_cases h : p.1+p.2 = 3*((2^n:ℕ):ℤ) - 3
  · exact ((born_front (by omega)).mpr hp).2 _ (by omega) (on_facet hn p h hd)
  rw [abs_le] at hd
  have ex : ∃ q ∈ nbrs p, q.1+q.2 = 3*((2^n:ℕ):ℤ) - 3 ∧
      |q.1-q.2| ≤ ((2^n:ℕ):ℤ)-1 := by
    by_cases h' : p.1+p.2 = 3*((2^n:ℕ):ℤ) - 4
    · by_cases hxy : p.1 ≤ p.2
      · refine ⟨(p.1+2,p.2-1), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
      · refine ⟨(p.1-1,p.2+2), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
    · by_cases hxy : p.1 ≤ p.2
      · refine ⟨(p.1+1,p.2-2), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
      · refine ⟨(p.1-2,p.2+1), ?_⟩
        rw [mem_nbrs', abs_le]; dsimp only; omega
  obtain ⟨q,hq,he,hb⟩ := ex
  exact old_neighbor (by omega) ht hp (on_facet hn q he hb) hq


end KnightGap

/- The inner region grows backwards by almost one knight move per turn. -/
namespace KnightCopy
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 OMA.S_oeis_a322051

def Agree (s t : ℕ) (p : Cell) : Prop :=
  p ∈ gen t ↔ p + tip s ∈ gen (s+t)

def Zone (s t : ℕ) (p : Cell) : Prop :=
  0 ≤ p.1+2*p.2 ∧ p.2 ≤ 2*p.1 ∧ 2*(t:ℤ)-3*(s:ℤ)+10 < p.2 ∧
    (3*(t:ℤ)-4*(s:ℤ) < p.1-p.2 ∨ p.1+p.2 < 3*(s:ℤ)-1)

end KnightCopy

/- A cell and its translate can be compared only at times with the
   correct parity. An occupied cell or an older neighbor then fixes
   its state at all later times. -/
namespace KnightSettle
open KnightBits KnightCopy OMA.S_oeis_a322051

def Locked (t : ℕ) (p : Cell) : Prop :=
  p ∈ gen t ∨ ∃ q ∈ nbrs p, q ∈ gen (t-1)

lemma stable {τ t : ℕ} {p : Cell} (hτ : 0 < τ) (ht : τ ≤ t)
    (h : Locked τ p) : p ∈ gen t ↔ p ∈ gen τ := by
  refine ⟨fun hp => ?_, fun hp => gen_le ht hp⟩
  rcases h with h | ⟨q, hn, hq⟩
  · exact h
  obtain ⟨u, _, hb⟩ := exists_born hp
  by_cases old : u ≤ τ
  · exact gen_le old hb.1
  obtain ⟨v, rfl⟩ : ∃ v, u = v+1 := ⟨u-1, by omega⟩
  have hq' := born_parent hb hn (gen_le (by omega) hq)
  exact (hq'.2 _ (by omega) hq).elim

lemma before {s τ t : ℕ} {p : Cell} (hs : s%2 = 0)
    (pre : ∀ u < s, p+tip s ∉ gen u)
    (matchBits : ∀ i ≤ τ, (p.1+p.2)%2 = (i:ℤ)%2 → Agree s i p)
    (ht : t ≤ τ) : Agree s t p := by
  constructor
  · intro hp
    obtain ⟨u, hu, hb⟩ := exists_born hp
    have he := matchBits u (by omega) (born_parity hb)
    exact gen_le (by omega : s+u ≤ s+t) (he.mp hb.1)
  · intro hp
    obtain ⟨u, hu, hb⟩ := exists_born hp
    have hstart : s ≤ u := le_of_not_gt fun hl => pre u hl hb.1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hstart
    have hpar := born_parity hb
    simp only [tip, Prod.fst_add, Prod.snd_add] at hpar
    have he := matchBits i (by omega) (by omega)
    exact gen_le (by omega : i ≤ t) (he.mpr hb.1)

theorem settle {s τ t : ℕ} {p : Cell} (hs : s%2 = 0) (hτ : 0 < τ)
    (pre : ∀ u < s, p+tip s ∉ gen u)
    (matchBits : ∀ i ≤ τ, (p.1+p.2)%2 = (i:ℤ)%2 → Agree s i p)
    (last : t ≤ τ ∨ (Locked τ p ∧ Locked (s+τ) (p+tip s))) : Agree s t p := by
  by_cases ht : t ≤ τ
  · exact before hs pre matchBits ht
  obtain ⟨ha,hb⟩ := last.resolve_left ht
  unfold Agree
  rw [stable hτ (by omega : τ ≤ t) ha,
    stable (by omega) (by omega : s+τ ≤ s+t) hb]
  exact before hs pre matchBits le_rfl

end KnightSettle



namespace KnightCopy
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightStrip OMA.S_oeis_a322051

def wall (c : ℕ) (p : Cell) : ℤ :=
  if c = 1 then p.1 + 2*p.2 else 2*p.1 - p.2

def Edge (c s : ℕ) (p q : Cell) : Prop :=
  0 ≤ p.1+2*p.2 ∧ p.2 ≤ 2*p.1 ∧
  0 < L c p ∧ L c p ≤ ((1+c : ℕ):ℤ)*s ∧
  (L c p ≠ ((1+c : ℕ):ℤ)*s ∨ wall c p ≠ 0) ∧
  q ∈ nbrs p ∧ wall c q < 0

def Inner (c s : ℕ) (p : Cell) : Prop :=
  L c p < ((1+c : ℕ):ℤ)*s - (if c = 1 then 8 else 1)

def Gates (s : ℕ) : Prop :=
  ∀ c : ℕ, c = 1 ∨ c = 2 → ∀ p q : Cell, Edge c s p q →
    ∀ t : ℕ, t+1 ≤ s ∨ Inner c s p → Agree s (t+1) p ∨ Agree s t q

lemma shift_nbr (p q a : Cell) : q+a ∈ nbrs (p+a) ↔ q ∈ nbrs p := by
  simp only [mem_nbrs, add_sub_add_right_eq_sub]

lemma together {s t : ℕ} {p : Cell} (h : Agree s t p)
    (adjacent : ∀ q ∈ nbrs p, Agree s t q) : Agree s (t+1) p := by
  unfold Agree at *
  rw [← Nat.add_assoc, birth_iff, birth_iff, h]
  apply or_congr_right
  have he : ((nbrs p).filter (fun q => q ∈ gen t)).card =
      ((nbrs (p+tip s)).filter (fun q => q ∈ gen (s+t))).card := by
    apply Finset.card_bij' (fun q _ => q + tip s) (fun q _ => q - tip s)
    · intro q hq
      obtain ⟨hn,hl⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(shift_nbr _ _ _).mpr hn, (adjacent q hn).mp hl⟩
    · intro q hq
      obtain ⟨hn,hl⟩ := Finset.mem_filter.mp hq
      have hq' : q - tip s ∈ nbrs p := (shift_nbr _ _ (tip s)).mp (by simpa using hn)
      exact Finset.mem_filter.mpr ⟨hq', (adjacent _ hq').mpr (by simpa using hl)⟩
    · intros; simp
    · intros; simp
  rw [he]

lemma outside {s t : ℕ} {p : Cell}
    (hs : 2*(t:ℤ) < p.1 ∨ 3*(t:ℤ) < p.1+p.2) : Agree s t p := by
  have off : ∀ (u : ℕ) (q : Cell), 2*(u:ℤ) < q.1 ∨ 3*(u:ℤ) < q.1+q.2 → q ∉ gen u := by
    intro u q h hq
    have hv := (extent hq).2.1
    have hd := sum_bound hq
    omega
  exact iff_of_false (off _ _ hs) (off _ _ (by simp [tip]; omega))

lemma center (s t : ℕ) : Agree s t (0,0) := by
  have h : (0,0) ∈ gen 0 := by simp [gen]
  have hp : (0,0) + tip s = tip s := by simp [tip]
  exact iff_of_true (gen_le (Nat.zero_le _) h)
    (by rw [hp]; exact gen_le (Nat.le_add_right _ _) (tip_live s))

lemma fixed {n t : ℕ} (hn : 5 ≤ n) (ht : 2^n ≤ t) {p : Cell}
    (h₁ : 3*((2^n:ℕ):ℤ)-4 ≤ p.1+p.2) (h₂ : p.1+p.2 ≤ 3*((2^n:ℕ):ℤ)-2)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) : p ∈ gen (t+1) ↔ p ∈ gen t := by
  refine ⟨fun hp => ?_, fun hp => gen_mono _ hp⟩
  by_contra h
  have hb : p ∈ front (2^n+(t+1-2^n)) := by
    rw [show 2^n+(t+1-2^n) = t+1 by omega, front, Nat.add_sub_cancel]
    exact Finset.mem_sdiff.mpr ⟨hp,h⟩
  exact KnightGap.no_low hn _ (by omega) p hb h₁ h₂ hd

lemma barrier {n t : ℕ} (hn : 5 ≤ n) (ht : 2^n ≤ t) {p : Cell}
    (h₁ : 3*((2^n:ℕ):ℤ)-4 ≤ p.1+p.2) (h₂ : p.1+p.2 ≤ 3*((2^n:ℕ):ℤ)-2)
    (hd : |p.1-p.2| ≤ ((2^n:ℕ):ℤ)-1) (agree : Agree (2^n) t p) :
    Agree (2^n) (t+1) p := by
  have ht' : 2^(n+1) ≤ 2^n+t := by rw [pow_succ]; omega
  have hn' : 5 ≤ n+1 := by omega
  unfold Agree at *
  rw [fixed hn ht h₁ h₂ hd, ← Nat.add_assoc, agree,
    fixed hn' ht' (p:=p+tip (2^n)) _ _ _]
  all_goals simp only [tip,Prod.fst_add,Prod.snd_add,pow_succ,Nat.cast_mul,Nat.cast_ofNat,
    abs_le] at *; omega


lemma deltas {p q : Cell} (hq : q ∈ nbrs p) :
    p.2 ≤ q.2 + 2 ∧ p.1 + 2*p.2 ≤ q.1 + 2*q.2 + 5 ∧
    2*p.1 - p.2 ≤ 2*q.1 - q.2 + 5 ∧
    p.1-p.2 ≤ q.1-q.2+3 ∧ q.1+q.2 ≤ p.1+p.2+3 := by
  have := (mem_nbrs' _ _).mp hq
  omega

lemma angular {s t : ℕ} {p q : Cell} (_hs : 32 ≤ s) (g : Gates s)
    (hp : Zone s (t+1) p) (nz : p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hx : p.1 ≤ 2*((t+1:ℕ):ℤ)) (hl : p.1+p.2 ≤ 3*((t+1:ℕ):ℤ))
    (hq : q ∈ nbrs p) (ho : q.1+2*q.2 < 0 ∨ 2*q.1 < q.2) :
    Agree s (t+1) p ∨ Agree s t q := by
  obtain ⟨hv,hd,hy,h⟩ := hp
  obtain ⟨_,hv',hd',_,_⟩ := deltas hq
  rcases ho with ho|ho
  · apply g 1 (Or.inl rfl) p q _ t
    · simp [Inner,L]; omega
    · refine ⟨hv,hd,?_,?_,?_,hq,ho⟩ <;> simp [L,wall] <;> omega
  · apply g 2 (Or.inr rfl) p q _ t
    · simp [Inner,L]; omega
    · refine ⟨hv,hd,?_,?_,?_,hq,by simp [wall]; omega⟩ <;> simp [L,wall] <;> omega

lemma copy {n : ℕ} (hn : 5 ≤ n) (g : Gates (2^n)) (t : ℕ)
    (ht : 3*t ≤ 4*2^n+2) (p : Cell) (hp : Zone (2^n) t p) :
    Agree (2^n) t p := by
  have hs : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hn
  induction t generalizing p with
  | zero =>
    by_cases hnz : p = (0,0)
    · subst p; exact center _ _
    · apply outside
      obtain ⟨x,y⟩ := p
      simp only [Zone, Prod.mk.injEq] at hp hnz ⊢
      omega
  | succ t ih =>
    by_cases hnz : p = (0,0)
    · subst p; exact center _ _
    have hnz' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hnz (Prod.ext h.1 h.2)
    by_cases hx : p.1 ≤ 2*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inl (by omega))
    by_cases hl : p.1+p.2 ≤ 3*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inr (by omega))
    have prev : Agree (2^n) t p := ih (by omega) p (by unfold Zone at *; omega)
    by_contra bad
    apply bad
    apply together prev
    intro q hq
    by_cases h : q.1+2*q.2 < 0 ∨ 2*q.1 < q.2
    · exact (angular hs g hp hnz' hx hl hq h).resolve_left bad
    by_cases hat : Zone (2^n) t q
    · exact ih (by omega) q hat
    have hd := deltas hq
    unfold Zone at hp hat
    by_cases he : 2^n ≤ t
    · exfalso
      apply bad
      apply barrier hn he _ _ _ prev
      · omega
      · omega
      · rw [abs_le]; omega
    · exact outside (Or.inr (by omega))

end KnightCopy

/- A finite gate test for the two outer rays of the moving region. -/
namespace KnightGate
open KnightBits KnightStrip KnightCopy

def ray (c : ℕ) (e : ℕ) : Cell :=
  if c = 1 then (2*(e:ℤ),-(e:ℤ)) else ((e:ℤ),2*(e:ℤ))

def readAt (c E seed : ℕ) (z : Cell) (i : ℤ) : Bool :=
  let num := ((1+c:ℕ):ℤ)*i - L c z
  if 0 ≤ (E:ℤ)+i ∧ 0 ≤ num then
    (get (run c (decide (E < 24)) seed ((E:ℤ)+i).toNat).2
      (num / (c:ℤ)).toNat).testBit (Y c z + 72).toNat
  else false

def lastAt (z : Cell) (b : ℤ) : ℤ := b - ((b - (z.1+z.2)) % 2)

def lockedBit (c E seed : ℕ) (z : Cell) (b : ℤ) : Bool :=
  readAt c E seed z (lastAt z b) ||
    steps.any (fun d => readAt c E seed (z+d) (lastAt (z+d) (b-1)))

def limit (c R : ℕ) (z : Cell) : ℤ :=
  min (R : ℤ) ((L c z + 7*(c : ℤ)) / ((1+c : ℕ):ℤ))

def same (c E u v : ℕ) (z : Cell) (b : ℤ) : Bool :=
  (List.range 15).all fun k =>
    let i := (k:ℤ)-1
    if i ≤ b ∧ (z.1+z.2)%2 = i%2 then
      readAt c E u z i == readAt c 24 v z i
    else true

def passedAt (c E R u v : ℕ) (z : Cell) (perm : Bool) : Bool :=
  let b := limit c R z
  same c E u v z b &&
    ((!perm && decide (b = (R:ℤ))) ||
       (lockedBit c E u z b && lockedBit c 24 v z b))

def checkEdge (c : ℕ) (m : ℕ × ℕ × ℕ × ℕ) (p d : Cell) : Bool :=
  let (E,R,u,v) := m
  let h := ((1+c:ℕ):ℤ)*(R:ℤ)
  let z := ray c E + p
  if wall c (p+d) < 0 ∧ L c p ≤ h ∧ (L c p ≠ h ∨ wall c p ≠ 0) ∧
      (E ≠ 0 ∨ (0 < L c p ∧ 0 ≤ z.1+2*z.2 ∧ z.2 ≤ 2*z.1)) then
    let perm := decide (L c p < h - (if c = 1 then 8 else 1))
    passedAt c E R u v p perm || passedAt c E R u v (p+d) perm
  else true

end KnightGate

/- Leading rows in the two processes on a window about a cone ray. -/
namespace KnightSeeds
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightPascal KnightStrip OMA.S_oeis_a322051

/-- Elapsed time capped at 24, remaining time capped at 32, and the
    two 137-bit masks in the respective leading coordinates. -/
def casesList : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 32, 4722366482869645213696, 281479271677952),
   (8, 24, 1208925819614629174706176, 18446744078004518912),
   (8, 32, 1208925819614629174706176, 18446744078004518913),
   (16, 16, 309485009821345068724781056, 1208944266640182155935744),
   (16, 32, 309485009821345068724781056, 1208944266640182156001281),
   (24, 0, 5192376086697341892868089873170432, 5192376086697341893149569144848384),
   (24, 8, 79228162514264337593543950336, 79228162514264337597838917632),
   (24, 16, 340287559297025160805267475521641381888, 340287559297025160805267475521641447425),
   (24, 24, 340282367000166625977638945025312161792, 340282367000166625977638945025312161793),
   (24, 32, 79228162514264337593543950336, 79228162514264337593543950336),
   (24, 32, 5192376086697341892868089873170432, 5192376086697341892868089873170432),
   (24, 32, 340282367000166625977638945025312161792, 340282367000166625977638945025312161792),
   (24, 32, 340287559297025160805267475521641381888, 340287559297025160805267475521641381888)]

/-- A bit at distance z from a tip has index z/2 in the Pascal row. -/
private def hit (r : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z ∧ z%2 = 0 ∧ ((z/2).toNat &&& r) = (z/2).toNat)

private lemma hit_iff {t k : ℕ} {y : ℤ} (h : (t:ℤ) - y < 2*((2^k:ℕ):ℤ)) :
    hit (t%2^k) ((t:ℤ) - y) = true ↔ Row t y := by
  rw [hit, decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨(((t:ℤ)-y)/2).toNat,(mask_low (n := k) ?_).mpr hc,?_⟩ <;> omega
  · rintro ⟨i,hi,he⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [show (((t:ℤ)-y)/2).toNat = i by omega]
    exact (mask_low (n := k) (by omega)).mp hi

private def earlyA (e : ℕ) : ℕ := 1 <<< (e+72)
private def earlyB (e r : ℕ) : ℕ := pack (fun i => hit r (48 + 2*(e:ℤ) - i)) 137
private def lateA (r : ℕ) : ℕ := pack (fun i => hit r ((i:ℤ)-96)) 137
private def lateB (r d : ℕ) : ℕ :=
  pack (fun i => hit r ((i:ℤ)-96) || hit r (48 - 2*(d:ℤ) - i)) 137


private lemma early_table0 : ∀ b : Bool,
    let u := 0
    let s := if b then 32 else 64
    (u, min (s-u) 32, earlyA u, earlyB u ((s+u-24)%64)) ∈ casesList := by decide +kernel

private lemma early_table1 : ∀ b : Bool,
    let u := 8
    let s := if b then 32 else 64
    (u, min (s-u) 32, earlyA u, earlyB u ((s+u-24)%64)) ∈ casesList := by decide +kernel

private lemma early_table2 : ∀ b : Bool,
    let u := 16
    let s := if b then 32 else 64
    (u, min (s-u) 32, earlyA u, earlyB u ((s+u-24)%64)) ∈ casesList := by decide +kernel

private lemma early_table : ∀ j : Fin 3, ∀ b : Bool,
    let u := 8*j.val
    let s := if b then 32 else 64
    (u,min (s-u) 32,earlyA u,earlyB u ((s+u-24)%64)) ∈ casesList := by
  intro j b
  fin_cases j
  · exact early_table0 b
  · exact early_table1 b
  · exact early_table2 b

private lemma late_table0 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (0+24+d)%32 = 0 →
    (24,d,lateA 0,lateB 0 d) ∈ casesList := by decide +kernel

private lemma late_table1 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (8+24+d)%32 = 0 →
    (24,d,lateA 8,lateB 8 d) ∈ casesList := by decide +kernel

private lemma late_table2 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (16+24+d)%32 = 0 →
    (24,d,lateA 16,lateB 16 d) ∈ casesList := by decide +kernel

private lemma late_table3 : ∀ k : Fin 5,
    let d := 8*k.val
    d = 32 ∨ (24+24+d)%32 = 0 →
    (24,d,lateA 24,lateB 24 d) ∈ casesList := by decide +kernel

private lemma late_table : ∀ j : Fin 4, ∀ k : Fin 5,
    let r := 8*j.val
    let d := 8*k.val
    d = 32 ∨ (r+24+d)%32 = 0 →
    (24,d,lateA r,lateB r d) ∈ casesList := by
  intro j k
  fin_cases j
  · exact late_table0 k
  · exact late_table1 k
  · exact late_table2 k
  · exact late_table3 k


private lemma early_mem {n e : ℕ} (hn : 5 ≤ n) (he : 8 ∣ e) (h : e < 24) :
    (min e 24, min (2^n-e) 32, earlyA e, earlyB e ((2^n+e-24)%64)) ∈ casesList := by
  have he' : e%8 = 0 := Nat.mod_eq_zero_of_dvd he
  have h₁ : (2:ℕ)^n = 32 ∨ 64 ≤ (2:ℕ)^n ∧ ((2:ℕ)^n)%64 = 0 := by
    by_cases h5 : n = 5
    · left; subst n; decide
    · right
      have h6 : 6 ≤ n := by omega
      exact ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h6,
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h6)⟩
  let j : Fin 3 := ⟨e/8, by omega⟩
  have hj : 8*j.val = e := by dsimp only [j]; omega
  rw [min_eq_left h.le]
  rcases h₁ with h₁|⟨h₁,h₂⟩
  · rw [h₁]
    simpa only [hj, if_true] using early_table j true
  · rw [show min (2^n-e) 32 = min (64-e) 32 by omega,
        show (2^n+e-24)%64 = (64+e-24)%64 by omega]
    simpa only [hj, Bool.false_eq_true, if_false] using early_table j false

private lemma late_mem {n e : ℕ} (hn : 5 ≤ n) (he : 8 ∣ e) (h : e ≤ 2^n) (ha : 24 ≤ e) :
    let r := (e-24)%32
    let d := min (2^n-e) 32
    (min e 24, d, lateA r, lateB r d) ∈ casesList := by
  have hs : ((2:ℕ)^n)%32 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hn)
  have he' : e%8 = 0 := Nat.mod_eq_zero_of_dvd he
  let j : Fin 4 := ⟨(e-24)%32/8, by omega⟩
  let k : Fin 5 := ⟨min (2^n-e) 32/8, by omega⟩
  have hj : 8*j.val = (e-24)%32 := by dsimp only [j]; omega
  have hk : 8*k.val = min (2^n-e) 32 := by dsimp only [k]; omega
  have htab := late_table j k
  dsimp only at htab ⊢
  rw [hj,hk] at htab
  rw [min_eq_right ha]
  exact htab (by omega)

private lemma early_a {e : ℕ} (h : e < 24) :
    Seed (e-24) (earlyA e) (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  rw [show e-24 = 0 by omega, row_zero, earlyA, KnightBits.single]
  omega

private lemma early_b {s e : ℕ} (hs : 32 ≤ s) (h : e < 24) :
    Seed (s+e-24) (earlyB e ((s+e-24)%64))
      ((s:ℤ)-e-72) ((s:ℤ)-e-72) ((s:ℤ)-e+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  rw [earlyB, pack_ok, and_iff_right (by omega)]
  rw [show 48+2*(e:ℤ)-((y-((s:ℤ)-e-72)).toNat:ℤ) = ((s+e-24:ℕ):ℤ)-y by omega]
  exact hit_iff (k := 6) (by omega)

private lemma late_a {e : ℕ} (ha : 24 ≤ e) :
    Seed (e-24) (lateA ((e-24)%32)) (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  rw [lateA, pack_ok, and_iff_right (by omega)]
  rw [show ((y-(-(e:ℤ)-72)).toNat:ℤ)-96 = ((e-24:ℕ):ℤ)-(-y) by omega,
      ← row_neg _ y]
  exact hit_iff (k := 5) (by omega)

private lemma hit_negative {r : ℕ} {z : ℤ} (h : z < 0) : hit r z = false := by
  simp [hit,not_le.mpr h]

/-- After the first three blocks the translated row splits into the
    ordinary row and a second copy. The second copy is out of range
    when the remaining time reaches 32. -/
private lemma late_b {n e : ℕ} (h : e ≤ 2^n) (ha : 24 ≤ e) :
    Seed (2^n+e-24) (lateB ((e-24)%32) (min (2^n-e) 32))
      (((2^n:ℕ):ℤ)-e-72) (((2^n:ℕ):ℤ)-e-72) (((2^n:ℕ):ℤ)-e+64) := by
  refine ⟨le_rfl, ?_⟩
  intro y hy hy'
  have hs : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by push_cast; rfl
  let i := (y-(((2^n:ℕ):ℤ)-e-72)).toNat
  have hi : (i:ℤ) = y-(((2^n:ℕ):ℤ)-e-72) := by dsimp only [i]; omega
  have h₁ : (i:ℤ)-96 = ((e-24:ℕ):ℤ) - (-(y - (2:ℤ)^n)) := by omega
  have h₂ : hit ((e-24)%32) (48-2*((min (2^n-e) 32:ℕ):ℤ)-i) =
      hit ((e-24)%32) (((e-24:ℕ):ℤ) - (y + (2:ℤ)^n)) := by
    by_cases h' : 2^n-e ≤ 32
    · rw [min_eq_left h']
      congr 1
      omega
    · rw [hit_negative (by omega),hit_negative (by omega)]
  rw [lateB, pack_ok, and_iff_right (by omega), Bool.or_eq_true,
      show (2^n+e-24:ℕ) = 2^n+(e-24) by omega, row_split (n := n) (by omega),
      h₁, h₂, ← row_neg _ (y-(2:ℤ)^n)]
  exact or_congr (hit_iff (k := 5) (by omega)) (hit_iff (k := 5) (by omega))

/-- The two seed windows on the negative ray reduce to thirteen
    possibilities, including the early window that starts at zero. -/
theorem masks {n e : ℕ} (hn : 5 ≤ n) (he : 8 ∣ e) (h : e ≤ 2^n) :
    ∃ u v : ℕ, (min e 24, min (2^n-e) 32, u,v) ∈ casesList ∧
      Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) ∧
      Seed (2^n+e-24) v (((2^n:ℕ):ℤ)-(e:ℤ)-72)
        (((2^n:ℕ):ℤ)-(e:ℤ)-72) (((2^n:ℕ):ℤ)-(e:ℤ)+64) := by
  have hs : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  rcases lt_or_ge e 24 with ha|ha
  · exact ⟨_, _, early_mem hn he ha, early_a ha, early_b hs ha⟩
  · exact ⟨_, _, late_mem hn he h ha, late_a ha, late_b h ha⟩


def stripCases : List (ℕ × ℕ × ℕ) :=
  [(0, 16, 4722366482869645213696),
   (8, 8, 1208925819614629174706176),
   (16, 0, 309485009821345068724781056)] ++
  casesList.map (fun x => (x.1, x.2.1, x.2.2.1))

private lemma strip_m4 : ∀ j : Fin 3,
    let e := 8 * j.val
    (min e 24, min (16 - e) 32, earlyA e) ∈ stripCases := by decide +kernel

theorem strip_masks {m e : ℕ} (hm : 4 ≤ m) (he : 8 ∣ e) (h : e ≤ 2^m) :
    ∃ u : ℕ, (min e 24, min (2^m - e) 32, u) ∈ stripCases ∧
      Seed (e - 24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) := by
  by_cases hm5 : 5 ≤ m
  · obtain ⟨u, v, hmem, hu, _⟩ := masks hm5 he h
    refine ⟨u, List.mem_append_right _ ?_, hu⟩
    exact List.mem_map.mpr ⟨(min e 24, min (2^m - e) 32, u, v), hmem, rfl⟩
  · have hm4 : m = 4 := by omega
    subst hm4
    have he16 : e ≤ 16 := by simpa using h
    have he8 : e % 8 = 0 := Nat.mod_eq_zero_of_dvd he
    let j : Fin 3 := ⟨e / 8, by omega⟩
    have hj : 8 * j.val = e := by dsimp only [j]; omega
    refine ⟨earlyA e, ?_, early_a (by omega)⟩
    have htab := strip_m4 j
    dsimp only at htab
    rwa [hj] at htab

end KnightSeeds

/- Read the finite band at a specified time relative to the ray origin. -/
namespace KnightGate
open KnightBits KnightStrip OMA.S_oeis_a322051

lemma ray_L {c : ℕ} (hc : c = 1 ∨ c = 2) (e w : ℕ) (z : Cell) :
    L c (ray c e + z + tip w) = ((1+c:ℕ):ℤ)*((w:ℤ)+e) + L c z := by
  rcases hc with rfl|rfl <;> simp [ray, L, tip] <;> omega

lemma ray_Y {c : ℕ} (hc : c = 1 ∨ c = 2) (e w : ℕ) (z : Cell) :
    Y c (ray c e + z + tip w) = (w:ℤ)-e + Y c z := by
  rcases hc with rfl|rfl <;> simp [ray, Y, tip] <;> omega

lemma ray_parity {c : ℕ} (hc : c = 1 ∨ c = 2) (e w : ℕ) (z : Cell) :
    ((ray c e + z + tip w).1 + (ray c e + z + tip w).2)%2 =
      ((w:ℤ)+e+(z.1+z.2))%2 := by
  rcases hc with rfl|rfl <;> simp [ray, tip] <;> omega

private lemma band_ready {c e w E : ℕ} (hc : c = 1 ∨ c = 2)
    (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24) :
    Ready c (w+e-24) (decide (E < 24)) := by
  by_cases h : E < 24
  · rw [decide_eq_true h, show w+e-24 = 0 by omega]
    exact ready_zero c
  · rw [decide_eq_false h]
    exact ready hc (by omega)

private lemma run_depth {c : ℕ} {z : Cell} {i : ℤ} (hc : c = 1 ∨ c = 2)
    (hpar : (z.1+z.2)%2 = i%2) (hlo : 0 ≤ ((1+c:ℕ):ℤ)*i - L c z)
    (hd : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ)) :
    let d := ((((1+c:ℕ):ℤ)*i - L c z) / (c:ℤ)).toNat
    d ≤ 7 ∧ (c:ℤ)*d = ((1+c:ℕ):ℤ)*i - L c z := by
  rcases hc with rfl|rfl <;> norm_num [L] at hlo hd ⊢ <;> omega

theorem readAt_ok {c e w E seed : ℕ} {z : Cell} {i : ℤ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24)
    (hs : Seed (w+e-24) seed ((w:ℤ)-e-72) ((w:ℤ)-e-72) ((w:ℤ)-e+64))
    (hlo : -2 ≤ i) (hhi : i ≤ 13) (hy : -21 ≤ Y c z) (hy' : Y c z ≤ 13)
    (hd : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ)) (hpar : (z.1+z.2)%2 = i%2) :
    readAt c E seed z i = true ↔
      ∃ t : ℕ, (t:ℤ) = (w:ℤ)+e+i ∧ ray c e + z + tip w ∈ gen t := by
  let k := ((E:ℤ)+i).toNat
  let d := ((((1+c:ℕ):ℤ)*i - L c z) / (c:ℤ)).toNat
  have hl := ray_L hc e w z
  have hx := ray_Y hc e w z
  dsimp only [readAt]
  split
  · rename_i test
    have hk : (k:ℤ) = (E:ℤ)+i := Int.toNat_of_nonneg test.1
    have ht : ((w+e-24+k:ℕ):ℤ) = (w:ℤ)+e+i := by omega
    have hd' : d ≤ 7 ∧ (c:ℤ)*d = ((1+c:ℕ):ℤ)*i - L c z :=
      run_depth hc hpar test.2 hd
    have hwidth : d ≤ width (decide (E < 24)) k := by
      unfold width
      split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega
    have hsite : Site c (w+e-24+k) d (ray c e + z + tip w) := by
      constructor
      · rcases hc with rfl|rfl <;> omega
      · rw [ray_parity hc]
        omega
    have hreach : Reach c k d (ray c e + z + tip w) ((w:ℤ)-e-72) ((w:ℤ)-e+64) := by
      unfold Reach
      rcases hc with rfl|rfl <;> omega
    have hm := match_all hc (band_ready hc he hw hE) hs k hwidth hsite hreach
    rw [show Y c (ray c e + z + tip w) - ((w:ℤ)-e-72) = Y c z + 72 by omega] at hm
    exact hm.trans ⟨fun h => ⟨_, ht, h⟩, fun ⟨t,h,hp⟩ => by rwa [show w+e-24+k = t by omega]⟩
  · rename_i test
    refine iff_of_false (by decide) ?_
    rintro ⟨t, ht, hp⟩
    have hm := speed hc hp
    rcases hc with rfl|rfl <;> omega

end KnightGate



namespace KnightGate
open KnightBits KnightStrip KnightCopy

/-- The two endpoints of a crossing lie within this range of the ray.
    The last inequality rules out earlier occupancy of the shifted endpoint. -/
def Near (c e : ℕ) (z : Cell) : Prop :=
  -((1+c:ℕ):ℤ) ≤ L c z ∧ L c z < 9*((1+c:ℕ):ℤ) ∧
  -13 ≤ Y c z ∧ Y c z ≤ 5 ∧ -((1+c:ℕ):ℤ) < ((1+c:ℕ):ℤ)*e + L c z

def Sound : Prop :=
  ∀ {c s e u v : ℕ} {z : Cell} {perm : Bool} {t : ℕ},
  (c = 1 ∨ c = 2) → 32 ≤ s → 8 ∣ s → 8 ∣ e → e ≤ s →
  Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64) →
  Seed (s+e-24) v ((s:ℤ)-e-72) ((s:ℤ)-e-72) ((s:ℤ)-e+64) →
  Near c e z → (t ≤ s ∨ perm = true) →
  passedAt c (min e 24) (min (s-e) 32) u v z perm = true →
  Agree s t (ray c e + z)

end KnightGate

namespace KnightEval
open KnightCopy KnightStrip KnightBits KnightGate KnightSeeds

/-- The inverse coordinates of a crossing point. Here `i` is the leading
    coordinate divided by the speed and `w` is the distance form for the ray. -/
def origin (c i w : ℕ) : Cell :=
  if c = 1 then (2*(i:ℤ)+(w:ℤ)%2, (w:ℤ)/2-i)
  else
    let x := (i:ℤ) + ((w:ℤ)+2)/3
    (x,2*x-w)

def origins (c : ℕ) : List Cell :=
  (List.range 8).flatMap fun i => (List.range 5).map (origin c i)

lemma origins_complete {c : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell}
    (hl : 0 ≤ L c p) (hh : L c p < 8*((1+c:ℕ):ℤ))
    (hw : 0 ≤ wall c p) (hw' : wall c p ≤ 4) : p ∈ origins c := by
  refine List.mem_flatMap.mpr ⟨(L c p).toNat / (1+c), List.mem_range.mpr ?_,
    List.mem_map.mpr ⟨(wall c p).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
  · rcases hc with rfl|rfl <;> omega
  · rcases hc with rfl|rfl <;> apply Prod.ext <;>
      simp [origin,L,wall] at * <;> omega

/-- Check all 640 (ray, crossing point, knight step) triples for a seed
    case. The geometric precondition in `checkEdge` selects actual edges. -/
def checkCase (m : ℕ×ℕ×ℕ×ℕ) : Bool :=
  [1,2].all fun c => (origins c).all fun p => steps.all fun d => checkEdge c m p d



def readAtTr (c E seed : ℕ) (tr : List Band) (z : Cell) (i : ℤ) : Bool :=
  let num := ((1+c:ℕ):ℤ)*i - L c z
  if 0 ≤ (E:ℤ)+i ∧ 0 ≤ num then
    let k := ((E:ℤ)+i).toNat
    let band := if k ≤ 37 then tr[37 - k]?.getD [] else (run c (decide (E < 24)) seed k).2
    (get band (num / (c:ℤ)).toNat).testBit (Y c z + 72).toNat
  else false

lemma readAtTr_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (E seed : ℕ) (z : Cell) (i : ℤ) :
    readAtTr c E seed (runTraceAux c (decide (E < 24)) seed 37).2.2 z i =
      readAt c E seed z i := by
  unfold readAtTr readAt
  dsimp only
  by_cases h1 : 0 ≤ (E:ℤ)+i ∧ 0 ≤ ((1+c:ℕ):ℤ)*i - L c z
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : ((E:ℤ)+i).toNat ≤ 37
    · rw [if_pos h2, runTraceAux_get hc _ _ 37 _ h2]
    · rw [if_neg h2]
  · rw [if_neg h1, if_neg h1]

def lockedBitTr (c E seed : ℕ) (tr : List Band) (z : Cell) (b : ℤ) : Bool :=
  readAtTr c E seed tr z (lastAt z b) ||
    steps.any (fun d => readAtTr c E seed tr (z+d) (lastAt (z+d) (b-1)))

def sameTr (c E u v : ℕ) (trU trV : List Band) (z : Cell) (b : ℤ) : Bool :=
  (List.range 15).all fun k =>
    let i := (k:ℤ)-1
    if i ≤ b ∧ (z.1+z.2)%2 = i%2 then
      readAtTr c E u trU z i == readAtTr c 24 v trV z i
    else true

def passedAtTr (c E R u v : ℕ) (trU trV : List Band) (z : Cell) (perm : Bool) : Bool :=
  let b := limit c R z
  sameTr c E u v trU trV z b &&
    ((!perm && decide (b = (R:ℤ))) ||
       (lockedBitTr c E u trU z b && lockedBitTr c 24 v trV z b))

def checkEdgeTr (c : ℕ) (m : ℕ × ℕ × ℕ × ℕ) (trU trV : List Band) (p d : Cell) : Bool :=
  let (E,R,u,v) := m
  let h := ((1+c:ℕ):ℤ)*(R:ℤ)
  let z := ray c E + p
  if wall c (p+d) < 0 ∧ L c p ≤ h ∧ (L c p ≠ h ∨ wall c p ≠ 0) ∧
      (E ≠ 0 ∨ (0 < L c p ∧ 0 ≤ z.1+2*z.2 ∧ z.2 ≤ 2*z.1)) then
    let perm := decide (L c p < h - (if c = 1 then 8 else 1))
    passedAtTr c E R u v trU trV p perm || passedAtTr c E R u v trU trV (p+d) perm
  else true

def checkCaseC (c : ℕ) (m : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (E, _, u, v) := m
  match runTraceAux c (decide (E < 24)) u 37, runTraceAux c false v 37 with
  | (_, _, trU), (_, _, trV) =>
    (origins c).all fun p => steps.all fun d => checkEdgeTr c m trU trV p d

lemma checkCaseC_eq {c : ℕ} (hc : c = 1 ∨ c = 2) (m : ℕ × ℕ × ℕ × ℕ) :
    checkCaseC c m = ((origins c).all fun p => steps.all fun d => checkEdge c m p d) := by
  rcases m with ⟨E, R, u, v⟩
  have hU : ∀ z i, readAtTr c E u (runTraceAux c (decide (E < 24)) u 37).2.2 z i = readAt c E u z i :=
    readAtTr_eq hc E u
  have hV : ∀ z i, readAtTr c 24 v (runTraceAux c false v 37).2.2 z i = readAt c 24 v z i :=
    readAtTr_eq hc 24 v
  simp only [checkCaseC, checkEdgeTr, checkEdge, passedAtTr, passedAt, sameTr, same,
    lockedBitTr, lockedBit, hU, hV]

def checkCaseFast (m : ℕ × ℕ × ℕ × ℕ) : Bool :=
  checkCaseC 1 m && checkCaseC 2 m

lemma checkCaseFast_eq (m : ℕ × ℕ × ℕ × ℕ) : checkCaseFast m = checkCase m := by
  simp only [checkCaseFast, checkCase, List.all_cons, List.all_nil, Bool.and_true,
    checkCaseC_eq (Or.inl rfl), checkCaseC_eq (Or.inr rfl)]

private theorem eval_0_1 : checkCaseC 1 (casesList.getD 0 (0,0,0,0)) = true := by decide +kernel
private theorem eval_0_2 : checkCaseC 2 (casesList.getD 0 (0,0,0,0)) = true := by decide +kernel
private theorem eval_1_1 : checkCaseC 1 (casesList.getD 1 (0,0,0,0)) = true := by decide +kernel
private theorem eval_1_2 : checkCaseC 2 (casesList.getD 1 (0,0,0,0)) = true := by decide +kernel
private theorem eval_2_1 : checkCaseC 1 (casesList.getD 2 (0,0,0,0)) = true := by decide +kernel
private theorem eval_2_2 : checkCaseC 2 (casesList.getD 2 (0,0,0,0)) = true := by decide +kernel
private theorem eval_3_1 : checkCaseC 1 (casesList.getD 3 (0,0,0,0)) = true := by decide +kernel
private theorem eval_3_2 : checkCaseC 2 (casesList.getD 3 (0,0,0,0)) = true := by decide +kernel
private theorem eval_4_1 : checkCaseC 1 (casesList.getD 4 (0,0,0,0)) = true := by decide +kernel
private theorem eval_4_2 : checkCaseC 2 (casesList.getD 4 (0,0,0,0)) = true := by decide +kernel
private theorem eval_5_1 : checkCaseC 1 (casesList.getD 5 (0,0,0,0)) = true := by decide +kernel
private theorem eval_5_2 : checkCaseC 2 (casesList.getD 5 (0,0,0,0)) = true := by decide +kernel
private theorem eval_6_1 : checkCaseC 1 (casesList.getD 6 (0,0,0,0)) = true := by decide +kernel
private theorem eval_6_2 : checkCaseC 2 (casesList.getD 6 (0,0,0,0)) = true := by decide +kernel
private theorem eval_7_1 : checkCaseC 1 (casesList.getD 7 (0,0,0,0)) = true := by decide +kernel
private theorem eval_7_2 : checkCaseC 2 (casesList.getD 7 (0,0,0,0)) = true := by decide +kernel
private theorem eval_8_1 : checkCaseC 1 (casesList.getD 8 (0,0,0,0)) = true := by decide +kernel
private theorem eval_8_2 : checkCaseC 2 (casesList.getD 8 (0,0,0,0)) = true := by decide +kernel
private theorem eval_9_1 : checkCaseC 1 (casesList.getD 9 (0,0,0,0)) = true := by decide +kernel
private theorem eval_9_2 : checkCaseC 2 (casesList.getD 9 (0,0,0,0)) = true := by decide +kernel
private theorem eval_10_1 : checkCaseC 1 (casesList.getD 10 (0,0,0,0)) = true := by decide +kernel
private theorem eval_10_2 : checkCaseC 2 (casesList.getD 10 (0,0,0,0)) = true := by decide +kernel
private theorem eval_11_1 : checkCaseC 1 (casesList.getD 11 (0,0,0,0)) = true := by decide +kernel
private theorem eval_11_2 : checkCaseC 2 (casesList.getD 11 (0,0,0,0)) = true := by decide +kernel
private theorem eval_12_1 : checkCaseC 1 (casesList.getD 12 (0,0,0,0)) = true := by decide +kernel
private theorem eval_12_2 : checkCaseC 2 (casesList.getD 12 (0,0,0,0)) = true := by decide +kernel

theorem all_pass : casesList.all checkCase = true := by
  have h : casesList = (List.range 13).map (fun i => casesList.getD i (0,0,0,0)) := by rfl
  rw [h]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    ← checkCaseFast_eq, checkCaseFast, eval_0_1, eval_0_2, eval_1_1, eval_1_2, eval_2_1, eval_2_2, eval_3_1, eval_3_2, eval_4_1, eval_4_2, eval_5_1, eval_5_2, eval_6_1, eval_6_2, eval_7_1, eval_7_2, eval_8_1, eval_8_2, eval_9_1, eval_9_2, eval_10_1, eval_10_2, eval_11_1, eval_11_2, eval_12_1, eval_12_2, Bool.and_self]

theorem passed {c : ℕ} (hc : c = 1 ∨ c = 2) {m : ℕ×ℕ×ℕ×ℕ} (hm : m ∈ casesList)
    {p d : Cell} (hp : p ∈ origins c) (hd : d ∈ steps) : checkEdge c m p d = true := by
  have h := all_pass
  simp only [checkCase, List.all_eq_true] at h
  exact h m hm c (by simpa using hc) p hp d hd

end KnightEval


namespace KnightGate
open KnightBits OMA.R_oeis_a322051_R1_H1_R1 KnightStrip KnightCopy KnightSeeds KnightEval OMA.S_oeis_a322051

lemma split_ray {c s : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell}
    (h₁ : 0 < L c p) (h₂ : L c p ≤ ((1+c:ℕ):ℤ)*s) :
    ∃ (e : ℕ) (x : Cell), 8 ∣ e ∧ e ≤ s ∧ p = ray c e + x ∧
      0 ≤ L c x ∧ L c x < 8*((1+c:ℕ):ℤ) := by
  let e := 8*((L c p).toNat / (8*(1+c)))
  refine ⟨e,p-ray c e,dvd_mul_right _ _,?_,by simp,?_⟩
  all_goals rcases hc with rfl|rfl <;>
    simp [e,ray,L] at h₁ h₂ ⊢ <;> omega

private lemma shift_wall (c e : ℕ) (p : Cell) :
    wall c (ray c e + p) = wall c p := by
  unfold wall ray
  split <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma endpoints {c e : ℕ} (hc : c = 1 ∨ c = 2) {x z : Cell}
    (hl : 0 ≤ L c x) (hh : L c x < 8*((1+c:ℕ):ℤ))
    (hw : 0 ≤ wall c x) (hx : 0 < L c (ray c e + x))
    (hz : z ∈ nbrs x) (hout : wall c z < 0) :
    wall c x ≤ 4 ∧ Near c e x ∧ Near c e z := by
  rw [mem_nbrs'] at hz
  rcases hc with rfl|rfl <;>
    simp [Near,L,Y,wall,ray] at hl hh hw hx hout ⊢ <;>
    rcases hz with h|h|h|h|h|h|h|h <;> omega

/-- The finite test caps the elapsed and remaining times independently.
    The latter cap still exceeds all normalized leading coordinates. -/
private lemma active {c s e : ℕ} (hc : c = 1 ∨ c = 2) (hes : e ≤ s)
    {x d : Cell} (hh : L c x < 8*((1+c:ℕ):ℤ))
    (ed : Edge c s (ray c e+x) (ray c e+(x+d))) :
    let E := min e 24
    let R := min (s-e) 32
    let h := ((1+c:ℕ):ℤ)*(R:ℤ)
    let z := ray c E + x
    (wall c (x+d) < 0 ∧ L c x ≤ h ∧ (L c x ≠ h ∨ wall c x ≠ 0) ∧
      (E ≠ 0 ∨ (0 < L c x ∧ 0 ≤ z.1+2*z.2 ∧ z.2 ≤ 2*z.1))) ∧
      (KnightCopy.Inner c s (ray c e+x) → L c x < h - (if c = 1 then 8 else 1)) := by
  obtain ⟨ha,hb,hl,hu,he,_,hw⟩ := ed
  rw [shift_wall] at hw he
  rcases hc with rfl|rfl <;>
    simp [KnightCopy.Inner,L,ray] at ha hb hl hu he hh hw ⊢ <;> omega

/-- Each crossing of either angular boundary settles one endpoint. -/
theorem gates {n : ℕ} (hn : 5 ≤ n) (sound : Sound) : Gates (2^n) := by
  have hs : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have hs' : 8 ∣ (2:ℕ)^n := pow_dvd_pow 2 (show 3 ≤ n by omega)
  intro c hc p q hed t ht
  obtain ⟨e,x,he,hes,rfl,hl,hh⟩ := split_ray hc hed.2.2.1 hed.2.2.2.1
  have hq := hed.2.2.2.2.2.1
  rw [← adj,List.mem_toFinset,List.mem_map] at hq
  obtain ⟨d,hd,rfl⟩ := hq
  rw [add_assoc] at hed ⊢
  obtain ⟨ok,hin⟩ := active hc hes hh hed
  have hw : 0 ≤ wall c x := by
    rw [← shift_wall c e]
    rcases hc with rfl|rfl
    · exact hed.1
    · simpa [wall] using sub_nonneg.mpr hed.2.1
  have hxd : x+d ∈ nbrs x := by
    rw [← adj,List.mem_toFinset,List.mem_map]
    exact ⟨d,hd,rfl⟩
  obtain ⟨hw',nx,nz⟩ := endpoints hc hl hh hw hed.2.2.1 hxd ok.1
  obtain ⟨u,v,hm,sa,sb⟩ := masks hn he hes
  have test := KnightEval.passed hc hm (origins_complete hc hl hh hw hw') hd
  dsimp only [checkEdge] at test
  rw [if_pos ok,Bool.or_eq_true] at test
  let perm := decide (L c x < ((1+c:ℕ):ℤ)*((min (2^n-e) 32:ℕ):ℤ) -
    (if c = 1 then 8 else 1))
  have ht' : t+1 ≤ 2^n ∨ perm = true :=
    ht.imp_right (fun h => decide_eq_true (hin h))
  rcases test with ha|hb
  · exact Or.inl (sound hc hs hs' he hes sa sb nx ht' ha)
  · exact Or.inr (sound hc hs hs' he hes sa sb nz (ht'.imp_left (by omega)) hb)

end KnightGate


namespace KnightGate
open KnightBits KnightStrip KnightCopy KnightSettle OMA.S_oeis_a322051

lemma limits {c s e : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2) (hs : 32 ≤ s)
    (hes : e ≤ s) (hn : Near c e z) :
    let b := limit c (min (s-e) 32) z
    0 ≤ b ∧ b ≤ 13 ∧ 0 < (e:ℤ)+b ∧ ((1+c:ℕ):ℤ)*b - L c z ≤ 7*(c:ℤ) := by
  obtain ⟨hl,hh,_,_,_⟩ := hn
  rcases hc with rfl|rfl <;> simp [limit] at hl hh ⊢ <;> omega

lemma center_L (c e : ℕ) (hc : c = 1 ∨ c = 2) :
    L c (ray c e) = ((1+c:ℕ):ℤ)*e := by
  rcases hc with rfl|rfl <;> simp [ray,L]
  omega

lemma center_parity (c e : ℕ) (he : 8 ∣ e) (z : Cell) :
    ((ray c e + z).1 + (ray c e + z).2)%2 = (z.1+z.2)%2 := by
  by_cases hc : c = 1 <;> simp [ray,hc] <;> omega

lemma early {c e s i : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2)
    (hp : ray c e + z + tip s ∈ gen i) :
    ((1+c:ℕ):ℤ)*e + L c z + ((1+c:ℕ):ℤ)*s ≤ ((1+c:ℕ):ℤ)*i := by
  have h := speed hc hp
  rw [L_add,L_add,center_L _ _ hc] at h
  have hv : L c (tip s) = ((1+c:ℕ):ℤ)*s := by
    rcases hc with rfl|rfl <;> simp [L,tip]
    omega
  rwa [hv] at h

lemma no_prior {c e s : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2)
    (hn : Near c e z) : ∀ u < s, ray c e + z + tip s ∉ gen u := by
  intro u hu hp
  have h := early hc hp
  have hv := hn.2.2.2.2
  rcases hc with rfl|rfl <;> simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h hv <;> omega

lemma too_early {c e s i : ℕ} {z : Cell} (hc : c = 1 ∨ c = 2) (hn : Near c e z)
    (hi : (i:ℤ) - e < -1) : Agree s i (ray c e + z) := by
  have hl := hn.1
  apply iff_of_false
  · intro hp
    have h := speed hc hp
    rw [L_add,center_L _ _ hc] at h
    rcases hc with rfl|rfl <;> simp at h hl <;> omega
  · intro hp
    have h := early hc hp
    rcases hc with rfl|rfl <;> simp at h hl <;> omega

lemma at_last (p : Cell) (b : ℤ) :
    b - 1 ≤ lastAt p b ∧ lastAt p b ≤ b ∧ (p.1+p.2)%2 = lastAt p b % 2 := by
  unfold lastAt
  omega

lemma bounds_step {c : ℕ} (hc : c = 1 ∨ c = 2) {d : Cell} (hd : d ∈ steps) :
    -3 ≤ Y c d ∧ Y c d ≤ 3 ∧ -((1+c:ℕ):ℤ) ≤ L c d := by
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide


lemma lock_ok {c e w E u : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24)
    (hs : Seed (w+e-24) u ((w:ℤ)-e-72) ((w:ℤ)-e-72) ((w:ℤ)-e+64))
    (hz : Near c e z) (hb : 0 ≤ b) (hb' : b ≤ 13) (hd : ((1+c:ℕ):ℤ)*b - L c z ≤ 7*(c:ℤ))
    (ht : (τ:ℤ) = (w:ℤ)+e+b) (test : lockedBit c E u z b = true) :
    Locked τ (ray c e + z + tip w) := by
  have hy := hz.2.2.1
  have hy' := hz.2.2.2.1
  rw [lockedBit, Bool.or_eq_true] at test
  rcases test with test|test
  · have ha := at_last z b
    have hk : ((1+c:ℕ):ℤ) * lastAt z b - L c z ≤ 7*(c:ℤ) := by
      rcases hc with rfl|rfl <;> omega
    have hh := readAt_ok (z:=z) (i:=lastAt z b) hc he hw hE hs (by omega)
      (by omega) (by omega) (by omega) hk ha.2.2
    obtain ⟨t,ht',hp⟩ := hh.mp test
    exact Or.inl (gen_le (by omega : t ≤ τ) hp)
  · obtain ⟨d,hmem,test⟩ := List.any_eq_true.mp test
    have hd' := bounds_step hc hmem
    have ha := at_last (z+d) (b-1)
    have hk : ((1+c:ℕ):ℤ) * lastAt (z+d) (b-1) - L c (z+d) ≤ 7*(c:ℤ) := by
      rw [L_add]
      rcases hc with rfl|rfl <;> omega
    have hh := readAt_ok (z:=z+d) (i:=lastAt (z+d) (b-1)) hc he hw hE hs (by omega)
      (by omega) (by rw [Y_add]; omega) (by rw [Y_add]; omega) hk ha.2.2
    obtain ⟨t,ht',hp⟩ := hh.mp test
    refine Or.inr ⟨_,?_,gen_le (by omega : t ≤ τ-1) hp⟩
    rw [← add_assoc,shift_nbr,← adj]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hmem,rfl⟩)

lemma read_live {c e w E u : ℕ} {z : Cell} {i : ℤ} {t : ℕ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hw : 8 ∣ w) (hE : E = min (w+e) 24)
    (hs : Seed (w+e-24) u ((w:ℤ)-e-72) ((w:ℤ)-e-72) ((w:ℤ)-e+64))
    (hz : Near c e z) (hi : -1 ≤ i) (hi' : i ≤ 13) (hd : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ))
    (ht : (t:ℤ) = (e:ℤ)+i) (hp : (z.1+z.2)%2 = i%2) :
    readAt c E u z i = true ↔ ray c e + z + tip w ∈ gen (w+t) := by
  rw [readAt_ok hc he hw hE hs (by omega) hi' (by have := hz.2.2.1; omega)
    (by have := hz.2.2.2.1; omega) hd hp]
  constructor
  · rintro ⟨r,hr,h⟩
    rwa [show w+t = r by omega]
  · intro h
    exact ⟨_,by omega,h⟩

lemma left_seed {e u : ℕ} (hs : Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64)) :
    Seed (0+e-24) u ((0:ℕ)-(e:ℤ)-72) ((0:ℕ)-(e:ℤ)-72) ((0:ℕ)-(e:ℤ)+64) := by
  simpa using hs

lemma plus_zero (p : Cell) : p + tip 0 = p := by
  ext <;> simp [tip]


lemma matched {c e s u v : ℕ} {z : Cell} {b : ℤ} {τ : ℕ}
    (hc : c = 1 ∨ c = 2) (he : 8 ∣ e) (hs : 8 ∣ s) (hs' : 32 ≤ s)
    (hA : Seed (e-24) u (-(e:ℤ)-72) (-(e:ℤ)-72) (-(e:ℤ)+64))
    (hB : Seed (s+e-24) v ((s:ℤ)-e-72) ((s:ℤ)-e-72) ((s:ℤ)-e+64))
    (hz : Near c e z) (hb : b ≤ 13) (hd : ((1+c:ℕ):ℤ)*b - L c z ≤ 7*(c:ℤ))
    (ht : (τ:ℤ) = (e:ℤ)+b) (test : same c (min e 24) u v z b = true) :
    ∀ t ≤ τ, ((ray c e + z).1+(ray c e + z).2)%2 = (t:ℤ)%2 → Agree s t (ray c e + z) := by
  intro t ht' hpar
  rw [center_parity _ _ he] at hpar
  by_cases low : (t:ℤ) - e < -1
  · exact too_early hc hz low
  let i := (t:ℤ) - e
  have hi : -1 ≤ i := by omega
  have hi' : i ≤ 13 := by omega
  have hip : (z.1+z.2)%2 = i%2 := by omega
  have hk : ((1+c:ℕ):ℤ)*i - L c z ≤ 7*(c:ℤ) := by
    rcases hc with rfl|rfl <;> omega
  have ra := read_live (w:=0) (i:=i) (t:=t) (E:=min e 24) hc he (by decide)
    (by omega) (left_seed hA) hz hi hi' hk (by omega) hip
  rw [plus_zero,zero_add] at ra
  have rb := read_live (i:=i) (t:=t) (E:=24) hc he hs (by omega) hB hz hi hi'
    hk (by omega) hip
  unfold same at test
  have hab := List.all_eq_true.mp test (i+1).toNat (List.mem_range.mpr (by omega))
  dsimp only at hab
  rw [show ((i+1).toNat:ℤ)-1 = i by omega, if_pos ⟨by omega,hip⟩, beq_iff_eq] at hab
  unfold Agree
  rw [← ra, ← rb, hab]

theorem sound : Sound := by
  intro c s e u v z perm t hc hs hs8 he hes hu hv hz ht hg
  let b := limit c (min (s-e) 32) z
  obtain ⟨hb,hb',hb₀,hd⟩ := limits hc hs hes hz
  let τ := ((e:ℤ)+b).toNat
  have hτ : (τ:ℤ) = (e:ℤ)+b := Int.toNat_of_nonneg (by exact le_of_lt hb₀)
  unfold passedAt at hg
  dsimp only at hg
  obtain ⟨hmatch,hrest⟩ := (Bool.and_eq_true _ _).mp hg
  apply settle (τ:=τ) (by omega) (by change 0 < ((e:ℤ)+b).toNat; omega)
    (no_prior hc hz) (matched hc he hs8 hs hu hv hz hb' hd hτ hmatch)
  rcases (Bool.or_eq_true _ _).mp hrest with time|perm'
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at time
    left
    have hcap : b = ((min (s-e) 32 : ℕ):ℤ) := time.2
    have hshort : b ≤ 13 := hb'
    have hsmall : t ≤ s := ht.resolve_right (by intro h; have := time.1; simp [h] at this)
    omega
  · right
    obtain ⟨ha,hb''⟩ := (Bool.and_eq_true _ _).mp perm'
    have A := lock_ok (w:=0) (τ:=τ) hc he (by decide) (by omega) (left_seed hu)
      hz hb hb' hd (by omega) ha
    rw [plus_zero] at A
    exact ⟨A,lock_ok hc he hs8 (by omega) hv hz hb hb' hd (by omega) hb''⟩

end KnightGate

namespace KnightUnguarded
open KnightBits KnightStrip KnightCopy OMA.R_oeis_a322051_R1_H1_R1 OMA.S_oeis_a322051

lemma angular_step {s t : ℕ} {p q : Cell} (ht : t + 1 ≤ s) (g : Gates s)
    (hp1 : 0 ≤ p.1 + 2*p.2) (hp2 : p.2 ≤ 2*p.1) (hnz : p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hx : p.1 ≤ 2*((t+1:ℕ):ℤ)) (hl : p.1 + p.2 ≤ 3*((t+1:ℕ):ℤ))
    (hapex1 : p.1 ≠ 2*(s:ℤ) ∨ p.1 + 2*p.2 ≠ 0)
    (hapex2 : p.1 + p.2 ≠ 3*(s:ℤ) ∨ 2*p.1 - p.2 ≠ 0)
    (hq : q ∈ nbrs p) (ho : q.1 + 2*q.2 < 0 ∨ 2*q.1 < q.2) :
    Agree s (t + 1) p ∨ Agree s t q := by
  rcases ho with ho | ho
  · apply g 1 (Or.inl rfl) p q _ t (Or.inl ht)
    refine ⟨hp1, hp2, ?_, ?_, ?_, hq, ?_⟩ <;>
      simp only [L, wall, ↓reduceIte] <;> push_cast <;> omega
  · apply g 2 (Or.inr rfl) p q _ t (Or.inl ht)
    refine ⟨hp1, hp2, ?_, ?_, ?_, hq, ?_⟩ <;>
      simp only [L, wall, show (2:ℕ) ≠ 1 by decide, ↓reduceIte] <;> push_cast <;> omega

lemma copy_lt {n : ℕ} (_hn : 5 ≤ n) (g : Gates (2^n)) (t : ℕ) (ht : t < 2^n)
    (p : Cell) (hp1 : 0 ≤ p.1 + 2*p.2) (hp2 : p.2 ≤ 2*p.1) :
    Agree (2^n) t p := by
  induction t generalizing p with
  | zero =>
    by_cases hnz : p = (0, 0)
    · subst p; exact center _ _
    · apply outside
      obtain ⟨x, y⟩ := p
      simp only [Prod.mk.injEq] at hnz hp1 hp2 ⊢
      omega
  | succ t ih =>
    by_cases hnz : p = (0, 0)
    · subst p; exact center _ _
    have hnz' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hnz (Prod.ext h.1 h.2)
    by_cases hx : p.1 ≤ 2*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inl (by omega))
    by_cases hl : p.1 + p.2 ≤ 3*((t+1:ℕ):ℤ)
    case neg => exact outside (Or.inr (by omega))
    have prev : Agree (2^n) t p := ih (by omega) p hp1 hp2
    by_contra bad
    apply bad
    apply together prev
    intro q hq
    by_cases ho : q.1 + 2*q.2 < 0 ∨ 2*q.1 < q.2
    · exact (angular_step (by omega) g hp1 hp2 hnz' hx hl
        (Or.inl (by omega)) (Or.inl (by omega)) hq ho).resolve_left bad
    · exact ih (by omega) q (by omega) (by omega)

theorem copy_unguarded {n : ℕ} (hn : 5 ≤ n) (g : Gates (2^n)) (t : ℕ) (ht : t ≤ 2^n)
    (p : Cell) (hp1 : 0 ≤ p.1 + 2*p.2) (hp2 : p.2 ≤ 2*p.1)
    (hapex : t < 2^n ∨ (p ≠ (2*(2:ℤ)^n, -(2:ℤ)^n) ∧ p ≠ ((2:ℤ)^n, 2*(2:ℤ)^n))) :
    Agree (2^n) t p := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact copy_lt hn g t hlt p hp1 hp2
  have hap := hapex.resolve_left (lt_irrefl _)
  have hpos : 0 < (2:ℕ)^n := by positivity
  obtain ⟨t0, ht0⟩ : ∃ t0, 2^n = t0 + 1 := ⟨2^n - 1, by omega⟩
  have ht0_lt : t0 < 2^n := by omega
  rw [ht0]
  by_cases hnz : p = (0, 0)
  · subst p; exact center _ _
  have hnz' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! h
    exact hnz (Prod.ext h.1 h.2)
  by_cases hx : p.1 ≤ 2*((t0+1:ℕ):ℤ)
  case neg => exact outside (Or.inl (by omega))
  by_cases hl : p.1 + p.2 ≤ 3*((t0+1:ℕ):ℤ)
  case neg => exact outside (Or.inr (by omega))
  have prev : Agree (t0 + 1) t0 p := by
    rw [← ht0]
    exact copy_lt hn g t0 ht0_lt p hp1 hp2
  by_contra bad
  apply bad
  apply together prev
  intro q hq
  have hcast : ((t0 + 1 : ℕ) : ℤ) = (2:ℤ)^n := by
    have : ((2^n : ℕ) : ℤ) = (2:ℤ)^n := by push_cast; rfl
    rw [← ht0]; exact this
  by_cases ho : q.1 + 2*q.2 < 0 ∨ 2*q.1 < q.2
  · have hg : Gates (t0 + 1) := ht0 ▸ g
    have hap1 : p.1 ≠ 2*((t0+1:ℕ):ℤ) ∨ p.1 + 2*p.2 ≠ 0 := by
      rw [hcast]
      by_contra! h
      exact hap.1 (Prod.ext (by omega) (by omega))
    have hap2 : p.1 + p.2 ≠ 3*((t0+1:ℕ):ℤ) ∨ 2*p.1 - p.2 ≠ 0 := by
      rw [hcast]
      by_contra! h
      exact hap.2 (Prod.ext (by omega) (by omega))
    exact (angular_step le_rfl hg hp1 hp2 hnz' hx hl hap1 hap2 hq ho).resolve_left bad
  · rw [← ht0]
    exact copy_lt hn g t0 ht0_lt q (by omega) (by omega)

end KnightUnguarded



namespace KnightDiamond
open Finset KnightBits KnightPascal KnightStrip KnightCopy
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

lemma no_diag_lag1 {t : ℕ} {p : Cell} (hsum : p.1 + p.2 = 3 * (t : ℤ) - 1) :
    p ∉ gen t := by
  intro hmem
  obtain ⟨u, hu_le, hb⟩ := exists_born hmem
  have hs := sum_bound hb.1
  have hu_eq : u = t := by omega
  subst hu_eq
  have hpar := born_parity hb
  omega

lemma on_diag_prev {n : ℕ} (hn : 5 ≤ n) (p : Cell)
    (hsum : p.1 + p.2 = 3 * (2 : ℤ)^n - 3)
    (hd : -(2 : ℤ)^n + 1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (2 : ℤ)^n - 1) :
    p ∈ gen (2^n - 1) := by
  have hpos : 32 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hcast : ((2^n - 1 : ℕ) : ℤ) = (2 : ℤ)^n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have heven : (2 : ℤ)^n % 2 = 0 := by
    have hdvd : (2 : ℤ)^1 ∣ (2 : ℤ)^n := pow_dvd_pow 2 (by omega : 1 ≤ n)
    rw [pow_one] at hdvd
    exact Int.emod_eq_zero_of_dvd hdvd
  rw [diagonal (by rw [hcast]; omega), row_full n]
  exact ⟨by omega, by omega, by omega⟩

theorem d2_empty {m : ℕ} (hm : 4 ≤ m) (j : ℕ) (a b : ℤ)
    (hab : -1 ≤ a + b ∨ a + b = -2 ∨ a + b = -4)
    (hlo : 3 * (j : ℤ) < b - a)
    (hhi : b - a < 4 * (2 : ℤ)^m - 3 * (j : ℤ)) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∉ gen (2^(m + 1) + j) := by
  let s : ℤ := (2 : ℤ)^m
  have hs16 : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * s := by dsimp only [s]; rw [pow_succ]; ring
  have hpowN : 32 ≤ (2 : ℕ)^(m + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ m + 1)
  have hcast2 : ((2^(m + 1) : ℕ) : ℤ) = 2 * s := by push_cast; exact hpowZ
  change (4 * s + a, 2 * s + b) ∉ gen (2^(m + 1) + j)
  induction j generalizing a b with
  | zero =>
    rw [Nat.add_zero]
    push_cast at hlo hhi
    by_cases hgt : 1 ≤ a + b
    · intro hmem
      have hsb := sum_bound hmem
      rw [hcast2] at hsb
      dsimp only at hsb
      omega
    by_cases hzero : a + b = 0
    · intro hmem
      have hdiag := (diagonal (p := (4 * s + a, 2 * s + b))
        (by rw [hcast2]; dsimp only; omega)).mp hmem
      rw [row_pow (m + 1), hpowZ] at hdiag
      dsimp only at hdiag
      omega
    by_cases hm1 : a + b = -1
    · exact no_diag_lag1 (by rw [hcast2]; dsimp only; omega)
    have h24 : a + b = -2 ∨ a + b = -4 := by omega
    intro hmem
    have hnot_prev : (4 * s + a, 2 * s + b) ∉ gen (2^(m + 1) - 1) := by
      have hcast1 : ((2^(m + 1) - 1 : ℕ) : ℤ) = 2 * s - 1 := by
        rw [Nat.cast_sub (by omega), hcast2]; rfl
      rcases h24 with h2 | h4
      · intro hp
        have hsb := sum_bound hp
        rw [hcast1] at hsb
        dsimp only at hsb
        omega
      · exact no_diag_lag1 (by rw [hcast1]; dsimp only; omega)
    have hborn : Born (2^(m + 1)) (4 * s + a, 2 * s + b) :=
      (born_front (by omega)).mpr (mem_sdiff.mpr ⟨hmem, hnot_prev⟩)
    have hcl := KnightStrip.clear (c := 2) (t := 2^(m + 1)) (Or.inr rfl)
      (pow_dvd_pow 2 (by omega : 3 ≤ m + 1)) hborn
    simp only [L, show (2 : ℕ) ≠ 1 by decide, if_false, hcast2, Nat.cast_ofNat] at hcl
    omega
  | succ j ih =>
    push_cast at hlo hhi
    have hnot_old : (4 * s + a, 2 * s + b) ∉ gen (2^(m + 1) + j) :=
      ih a b hab (by omega) (by omega)
    by_cases h24 : a + b = -2 ∨ a + b = -4
    · rw [← Nat.add_assoc]
      intro hmem
      have hfix := (KnightCopy.fixed (n := m + 1) (t := 2^(m + 1) + j)
        (by omega : 5 ≤ m + 1) (Nat.le_add_right _ _)
        (p := (4 * s + a, 2 * s + b))
        (by rw [hcast2]; dsimp only; omega)
        (by rw [hcast2]; dsimp only; omega)
        (by rw [hcast2, abs_le]; dsimp only; omega)).mp hmem
      exact hnot_old hfix
    have hge1 : -1 ≤ a + b := by omega
    rw [← Nat.add_assoc]
    intro hmem
    have hcard : ((nbrs (4 * s + a, 2 * s + b)).filter (· ∈ gen (2^(m + 1) + j))).card = 1 :=
      ((birth_iff _ _).mp hmem).resolve_left hnot_old
    by_cases hzero : a + b = 0
    · let q1 : Cell := (4 * s + a - 1, 2 * s + b - 2)
      let q2 : Cell := (4 * s + a - 2, 2 * s + b - 1)
      have hq1_nbr : q1 ∈ nbrs (4 * s + a, 2 * s + b) := by
        rw [mem_nbrs']; dsimp only [q1]; omega
      have hq2_nbr : q2 ∈ nbrs (4 * s + a, 2 * s + b) := by
        rw [mem_nbrs']; dsimp only [q2]; omega
      have hq1_gen : q1 ∈ gen (2^(m + 1) + j) :=
        gen_le (by omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + j)
          (on_diag_prev (n := m + 1) (by omega) q1
            (by rw [hpowZ]; dsimp only [q1]; omega)
            (by rw [hpowZ]; dsimp only [q1]; omega))
      have hq2_gen : q2 ∈ gen (2^(m + 1) + j) :=
        gen_le (by omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + j)
          (on_diag_prev (n := m + 1) (by omega) q2
            (by rw [hpowZ]; dsimp only [q2]; omega)
            (by rw [hpowZ]; dsimp only [q2]; omega))
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard
      have e1 : q1 = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨hq1_nbr, hq1_gen⟩)
      have e2 : q2 = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨hq2_nbr, hq2_gen⟩)
      have hfst := congrArg Prod.fst (e1.trans e2.symm)
      dsimp only [q1, q2] at hfst
      omega
    · obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 <
        ((nbrs (4 * s + a, 2 * s + b)).filter (· ∈ gen (2^(m + 1) + j))).card)
      obtain ⟨hq_nbr, hq_gen⟩ := mem_filter.mp hq
      let aq : ℤ := q.1 - 4 * s
      let bq : ℤ := q.2 - 2 * s
      have hq_eq : (4 * s + aq, 2 * s + bq) = q := by
        ext <;> dsimp only [aq, bq] <;> ring
      have hstep := (mem_nbrs' _ _).mp hq_nbr
      have hab_q : -1 ≤ aq + bq ∨ aq + bq = -2 ∨ aq + bq = -4 := by
        dsimp only [aq, bq]
        rcases hstep with h | h | h | h | h | h | h | h <;> omega
      have hlo_q : 3 * (j : ℤ) < bq - aq := by
        dsimp only [aq, bq]
        rcases hstep with h | h | h | h | h | h | h | h <;> omega
      have hhi_q : bq - aq < 4 * s - 3 * (j : ℤ) := by
        dsimp only [aq, bq]
        rcases hstep with h | h | h | h | h | h | h | h <;> omega
      exact ih aq bq hab_q hlo_q hhi_q (hq_eq.symm ▸ hq_gen)

end KnightDiamond


namespace KnightPacked
open Finset OMA.S_oeis_a322051

def sqBit (x y : ℤ) : ℕ := (1049600 + 1024*x + y).toNat

def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 1026) (u >>> 2049) (u <<< 1022) (u <<< 2047)
    (u >>> 1022) (u >>> 2047) (u <<< 1026) (u <<< 2049)

def packed : ℕ → ℕ
  | 0 => 1 <<< 1049600
  | n+1 => nextPacked (packed n)

lemma singleBit (a b c d e f g h i : ℕ) :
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

def alive (n : ℕ) (p : ℤ × ℤ) := decide (p ∈ gen n)

lemma nbCount (n : ℕ) (x y : ℤ) :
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

lemma ruleStep (n : ℕ) (x y : ℤ) :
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

lemma bit_one (k i : ℕ) : ((1 : ℕ) <<< k).testBit i = true ↔ k = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

set_option maxHeartbeats 1600000 in
lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 800 ∧ -x + 2*n ≤ 800)
    (hy : y + 2*n ≤ 800 ∧ -y + 2*n ≤ 800) :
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

end KnightPacked


namespace KnightSectorAnalytic

open Finset KnightBits KnightPascal KnightStrip KnightCopy KnightGate KnightSettle
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

lemma diagonal_dark (t : ℕ) (x : ℤ) (hx : x ≠ 0) : (x, x) ∉ gen t := by
  induction t with
  | zero => simp [gen, hx]
  | succ t ih =>
    intro hmem
    exact (off_lines (Finset.mem_sdiff.mpr ⟨hmem, ih⟩)).2.2 rfl

lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t + 1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [KnightBits.birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl | rfl
      · exact ⟨hmem.2, h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2, hmem.2⟩
    exact hne (((hq a).mp ⟨ha, hab.1⟩).trans ((hq b).mp ⟨hb, hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha' | rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha, h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl | hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb, h₂⟩

theorem upper_speed2 {k : ℕ} (hk : 5 ≤ k) (w : ℕ) (x y : ℤ)
    (hab : 3 * (2 : ℤ)^k - 1 ≤ x + y ∨ x + y = 3 * (2 : ℤ)^k - 2 ∨ x + y = 3 * (2 : ℤ)^k - 4)
    (hx : (2 : ℤ)^k + 2 * (w : ℤ) < x)
    (hy : (2 : ℤ)^k + 2 * (w : ℤ) < y) :
    (x, y) ∉ gen (2^k + w) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  let s : ℤ := (2 : ℤ)^m
  have hs16 : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * s := by dsimp only [s]; rw [pow_succ]; ring
  have hcast : ((2^(m + 1) : ℕ) : ℤ) = 2 * s := by push_cast; exact hpowZ
  induction w generalizing x y with
  | zero =>
    rw [Nat.add_zero]
    rw [hpowZ] at hab hx hy
    push_cast at hx hy
    let a := x - 4 * s
    let b := y - 2 * s
    have hxy : (4 * s + a, 2 * s + b) = (x, y) := by
      ext <;> dsimp only [a, b] <;> ring
    by_cases hle : y - x + 2 * s ≤ 0
    · intro hmem
      have hsb := KnightBits.sum_bound hmem
      rw [hcast] at hsb
      dsimp only at hsb
      clear hmem
      omega
    by_cases hhi : 4 * s ≤ y - x + 2 * s
    · intro hmem
      have hext := (KnightBits.extent hmem).2.2.2
      rw [hcast] at hext
      dsimp only at hext
      clear hmem
      omega
    · rw [← hxy]
      exact KnightDiamond.d2_empty hm 0 a b
        (by dsimp only [a, b]; omega)
        (by dsimp only [a, b]; push_cast; omega)
        (by dsimp only [a, b]; push_cast; omega)
  | succ w ih =>
    have hnot_old : (x, y) ∉ gen (2^(m + 1) + w) :=
      ih x y hab (by push_cast at hx ⊢; omega) (by push_cast at hy ⊢; omega)
    rw [hpowZ] at hab hx hy
    push_cast at hx hy
    by_cases hhi : 2 * s ≤ y - x
    · intro hmem
      have hext := (KnightBits.extent hmem).2.2.2
      push_cast [hcast] at hext
      clear hmem hnot_old
      omega
    by_cases h24 : x + y = 3 * (2 * s) - 2 ∨ x + y = 3 * (2 * s) - 4
    · rw [← Nat.add_assoc]
      intro hmem
      have hfix := (KnightCopy.fixed (n := m + 1) (t := 2^(m + 1) + w) hk
        (Nat.le_add_right _ _) (p := (x, y))
        (by clear hmem hnot_old; rw [hcast]; dsimp only; omega)
        (by clear hmem hnot_old; rw [hcast]; dsimp only; omega)
        (by clear hmem hnot_old; rw [hcast, abs_le]; dsimp only; omega)).mp hmem
      exact hnot_old hfix
    rw [← Nat.add_assoc]
    intro hmem
    have hcard : ((nbrs (x, y)).filter (· ∈ gen (2^(m + 1) + w))).card = 1 :=
      ((KnightBits.birth_iff _ _).mp hmem).resolve_left hnot_old
    by_cases hzero : x + y = 3 * (2 * s)
    · let q1 : Cell := (x - 1, y - 2)
      let q2 : Cell := (x - 2, y - 1)
      have hq1_nbr : q1 ∈ nbrs (x, y) := by
        clear hcard hmem hnot_old; rw [mem_nbrs']; dsimp only [q1]; omega
      have hq2_nbr : q2 ∈ nbrs (x, y) := by
        clear hcard hmem hnot_old; rw [mem_nbrs']; dsimp only [q2]; omega
      have hpowN : 32 ≤ (2 : ℕ)^(m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      have hq1_gen : q1 ∈ gen (2^(m + 1) + w) :=
        KnightBits.gen_le (by clear hcard hmem hnot_old; omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + w)
          (KnightDiamond.on_diag_prev hk q1
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q1]; omega)
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q1]; omega))
      have hq2_gen : q2 ∈ gen (2^(m + 1) + w) :=
        KnightBits.gen_le (by clear hcard hmem hnot_old; omega : 2^(m + 1) - 1 ≤ 2^(m + 1) + w)
          (KnightDiamond.on_diag_prev hk q2
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q2]; omega)
            (by clear hcard hmem hnot_old; rw [hpowZ]; dsimp only [q2]; omega))
      have hm1 : q1 ∈ (nbrs (x, y)).filter (· ∈ gen (2^(m + 1) + w)) :=
        Finset.mem_filter.mpr ⟨hq1_nbr, hq1_gen⟩
      have hm2 : q2 ∈ (nbrs (x, y)).filter (· ∈ gen (2^(m + 1) + w)) :=
        Finset.mem_filter.mpr ⟨hq2_nbr, hq2_gen⟩
      have heq : q1 = q2 :=
        Finset.card_le_one.mp (Nat.le_of_eq hcard) q1 hm1 q2 hm2
      have hfst := congrArg Prod.fst heq
      dsimp only [q1, q2] at hfst
      clear hcard hm1 hm2 hq1_gen hq2_gen hnot_old hmem
      omega
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
      obtain ⟨hq_nbr, hq_gen⟩ := Finset.mem_filter.mp hq
      have hstep := (mem_nbrs' _ _).mp hq_nbr
      dsimp only at hstep
      clear hcard hq hnot_old hmem
      exact ih q.1 q.2
        (by clear hq_gen; rw [hpowZ]; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
        (by clear hq_gen; rw [hpowZ]; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
        (by clear hq_gen; rw [hpowZ]; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
        hq_gen

lemma upper_2s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a b : ℤ)
    (hab : -1 ≤ a + b ∨ a + b = -2 ∨ a + b = -4)
    (hb : 2 * (u : ℤ) < b) (ha : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∉ gen (2 * 2^m + u) := by
  have hk : 5 ≤ m + 1 := by omega
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  rw [hpowN]
  apply upper_speed2 hk u
  · rw [hpowZ]; omega
  · rw [hpowZ]; omega
  · rw [hpowZ]; omega

lemma upper_6s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a b : ℤ)
    (hab : -6 * (2 : ℤ)^m - 1 ≤ a + b)
    (hb : 2 * (u : ℤ) < b) (ha : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∉ gen (6 * 2^m + u) := by
  have hk : 5 ≤ m + 2 := by omega
  have hpowN : 6 * 2^m + u = 2^(m + 2) + (2 * 2^m + u) := by rw [pow_succ, pow_succ]; omega
  have hpowZ : (2 : ℤ)^(m + 2) = 4 * (2 : ℤ)^m := by rw [pow_succ, pow_succ]; ring
  have hcast : ((2 * 2^m + u : ℕ) : ℤ) = 2 * (2 : ℤ)^m + (u : ℤ) := by push_cast; ring
  rw [hpowN]
  apply upper_speed2 hk (2 * 2^m + u)
  · rw [hpowZ]; left; omega
  · rw [hpowZ, hcast]; omega
  · rw [hpowZ, hcast]; omega

lemma no_diag_lag24_even {t : ℕ} (htpos : 0 < t) (ht8 : 8 ∣ t) {p : Cell}
    (hsum : p.1 + p.2 = 3 * (t : ℤ) - 2 ∨ p.1 + p.2 = 3 * (t : ℤ) - 4) : p ∉ gen t := by
  intro hmem
  have hnot_prev : p ∉ gen (t - 1) := by
    have hc : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by rw [Nat.cast_sub htpos]; rfl
    rcases hsum with h2 | h4
    · intro hp
      have hsb := KnightBits.sum_bound hp
      clear hmem hp
      omega
    · exact KnightDiamond.no_diag_lag1 (by clear hmem; rw [hc]; omega)
  have hborn : KnightBits.Born t p :=
    (KnightBits.born_front htpos).mpr (Finset.mem_sdiff.mpr ⟨hmem, hnot_prev⟩)
  have hcl := KnightStrip.clear (c := 2) (t := t) (Or.inr rfl) ht8 hborn
  simp only [KnightStrip.L, show (2 : ℕ) ≠ 1 by decide, if_false, Nat.cast_ofNat] at hcl
  clear hmem hnot_prev hborn
  omega

lemma zero_6s_live {m : ℕ} :
    (10 * (2 : ℤ)^m, 8 * (2 : ℤ)^m) ∈ gen (6 * 2^m) := by
  have hcast : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  rw [KnightPascal.diagonal (p := (10 * (2 : ℤ)^m, 8 * (2 : ℤ)^m)) (by rw [hcast]; dsimp only; ring)]
  rw [show 6 * 2^m = 2^(m + 1) * 3 by rw [pow_succ]; ring]
  rw [KnightPascal.row_mul (m + 1) 3]
  refine ⟨1, ?_, ?_⟩
  · exact ⟨1, rfl, by omega⟩
  · dsimp only
    rw [pow_succ]
    ring

lemma zero_2s_sum0 {m : ℕ} (a b : ℤ) (hab : a + b = 0)
    (_hlo : -2 * (2 : ℤ)^m < b - a) (hhi : b - a < 4 * (2 : ℤ)^m) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m) ↔ a = 0 ∧ b = 0 := by
  have hcast : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; ring
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  have hpos : 0 < (2 : ℤ)^m := by positivity
  rw [KnightPascal.diagonal (p := (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b))
    (by rw [hcast]; dsimp only; omega)]
  rw [hpowN, KnightPascal.row_pow (m + 1), hpowZ]
  dsimp only
  omega

lemma zero_6s_sum0 {m : ℕ} (a b : ℤ) (hab : a + b = 0)
    (hlo : -2 * (2 : ℤ)^m < b - a) (hhi : b - a < 4 * (2 : ℤ)^m) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m) ↔ a = 0 ∧ b = 0 := by
  have hcast : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  have hpos : 0 < (2 : ℤ)^m := by positivity
  constructor
  · intro hmem
    rw [KnightPascal.diagonal (p := (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b))
      (by clear hmem; rw [hcast]; dsimp only; omega)] at hmem
    rw [show 6 * 2^m = 2^(m + 1) * 3 by rw [pow_succ]; ring,
      KnightPascal.row_mul (m + 1) 3] at hmem
    obtain ⟨Z, ⟨i, hi, rfl⟩, hZ⟩ := hmem
    dsimp only at hZ
    rw [hpowZ] at hZ
    have hile := hi.le
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      push_cast at hZ <;> omega
  · rintro ⟨rfl, rfl⟩
    simpa using zero_6s_live (m := m)

lemma row_b2u_of_shift {s : ℤ} {t0 : ℕ} {vx vy : ℤ}
    (_hs16 : 16 ≤ s)
    (hzero : ∀ a : ℤ, 0 ≤ a → ((vx + a, vy) ∈ gen t0 ↔ a = 0))
    (hupper : ∀ u : ℕ, ∀ a b : ℤ, (-1 ≤ a + b ∨ a + b = -2 ∨ a + b = -4) →
      2 * (u : ℤ) < b → 2 * (u : ℤ) < 2 * s + a → (vx + a, vy + b) ∉ gen (t0 + u))
    (hd2 : ∀ u : ℕ, ∀ a : ℤ, -(u : ℤ) - 2 ≤ a → a < -(u : ℤ) →
      2 * (u : ℤ) < 2 * s + a → (vx + a, vy + 2 * (u : ℤ)) ∉ gen (t0 + u))
    (u : ℕ) (a : ℤ) (ha_lo : -(u : ℤ) ≤ a) (ha_hi : 2 * (u : ℤ) < 2 * s + a) :
    (vx + a, vy + 2 * (u : ℤ)) ∈ gen (t0 + u) ↔ KnightPascal.Row u a := by
  induction u generalizing a with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, KnightPascal.row_zero]
    exact hzero a (by omega)
  | succ u ih =>
    rw [Nat.cast_add, Nat.cast_one] at ha_lo ha_hi ⊢
    rw [show vy + 2 * ((u : ℤ) + 1) = vy + (2 * (u : ℤ) + 2) by ring, ← Nat.add_assoc]
    have hold : (vx + a, vy + (2 * (u : ℤ) + 2)) ∉ gen (t0 + u) :=
      hupper u a (2 * (u : ℤ) + 2) (by omega) (by omega) (by omega)
    let q1 : Cell := (vx + (a - 1), vy + 2 * (u : ℤ))
    let q2 : Cell := (vx + (a + 1), vy + 2 * (u : ℤ))
    have hq1_n : q1 ∈ nbrs (vx + a, vy + (2 * (u : ℤ) + 2)) := by
      clear hold; rw [mem_nbrs']; dsimp only [q1]; omega
    have hq2_n : q2 ∈ nbrs (vx + a, vy + (2 * (u : ℤ) + 2)) := by
      clear hold; rw [mem_nbrs']; dsimp only [q2]; omega
    have hne : q1 ≠ q2 := by
      intro he
      have := congrArg Prod.fst he
      dsimp only [q1, q2] at this
      clear hold hq1_n hq2_n
      omega
    have honly : ∀ q ∈ nbrs (vx + a, vy + (2 * (u : ℤ) + 2)), q ∈ gen (t0 + u) → q = q1 ∨ q = q2 := by
      rintro ⟨qx, qy⟩ hqn hqg
      have hstep := (mem_nbrs' _ _).mp hqn
      dsimp only at hstep
      have hkill : 2 * (u : ℤ) < qy - vy → False := by
        intro hby
        have heq : (vx + (qx - vx), vy + (qy - vy)) = (qx, qy) :=
          Prod.ext (by dsimp only; ring) (by dsimp only; ring)
        exact hupper u (qx - vx) (qy - vy)
          (by clear hold hqg hqn; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
          hby
          (by clear hold hqg hqn; rcases hstep with h | h | h | h | h | h | h | h <;> omega)
          (by rwa [heq])
      clear hold hqg hqn
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hkill (by omega)).elim
      · exact (hkill (by omega)).elim
      · exact (hkill (by omega)).elim
      · exact (hkill (by omega)).elim
      · right; exact Prod.ext (by dsimp only [q2]; omega) (by dsimp only [q2]; omega)
      · exact (hkill (by omega)).elim
      · left; exact Prod.ext (by dsimp only [q1]; omega) (by dsimp only [q1]; omega)
      · exact (hkill (by omega)).elim
    rw [two_slots hold hq1_n hq2_n hne honly, KnightPascal.row_step]
    have hq2_iff : q2 ∈ gen (t0 + u) ↔ KnightPascal.Row u (a + 1) :=
      ih (a + 1) (by clear hold honly; omega) (by clear hold honly; omega)
    have hq1_iff : q1 ∈ gen (t0 + u) ↔ KnightPascal.Row u (a - 1) := by
      by_cases hlo1 : -(u : ℤ) ≤ a - 1
      · exact ih (a - 1) hlo1 (by clear hold honly hq2_iff; omega)
      · have hnr : ¬ KnightPascal.Row u (a - 1) := by
          intro hr
          have hb := hr.bounds
          clear hold honly hq2_iff
          omega
        exact iff_of_false (hd2 u (a - 1)
          (by clear hold honly hq2_iff; omega)
          (by clear hold honly hq2_iff; omega)
          (by clear hold honly hq2_iff; omega)) hnr
    rw [hq1_iff, hq2_iff]

lemma row_b2u_2s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a : ℤ)
    (ha_lo : -(u : ℤ) ≤ a) (ha_hi : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + 2 * (u : ℤ)) ∈ gen (2 * 2^m + u) ↔
      KnightPascal.Row u a := by
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hcast : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; ring
  apply row_b2u_of_shift hs16
  · intro a0 ha0
    by_cases h0 : a0 = 0
    · subst h0
      simp only [add_zero, iff_true]
      have htip := KnightBits.tip_live (2 * 2^m)
      unfold KnightBits.tip at htip
      rw [hcast] at htip
      have heq : (4 * (2 : ℤ)^m, 2 * (2 : ℤ)^m) = (2 * (2 * (2 : ℤ)^m), 2 * (2 : ℤ)^m) :=
        Prod.ext (by ring) rfl
      rwa [heq]
    · refine iff_of_false ?_ h0
      intro hmem
      have hsb := KnightBits.sum_bound hmem
      rw [hcast] at hsb
      dsimp only at hsb
      clear hmem
      omega
  · exact upper_2s hm
  · intro u0 a0 hlo0 hhi0 hba0
    rw [hpowN]
    exact KnightDiamond.d2_empty hm u0 a0 (2 * (u0 : ℤ))
      (by omega) (by omega) (by omega)
  · exact ha_lo
  · exact ha_hi

lemma zero_6s_top_dead {m : ℕ} (hm : 4 ≤ m) (a : ℤ) (hlo : -2 * (2 : ℤ)^m < a) (hhi : a < 0) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m) ∉ gen (6 * 2^m) := by
  let s : ℤ := (2 : ℤ)^m
  have hs16 : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hpowZ : (2 : ℤ)^(m + 1) = 2 * s := by dsimp only [s]; rw [pow_succ]; ring
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have htime : 6 * 2^m = 2 * 2^(m + 1) + 2 * 2^m := by rw [pow_succ]; omega
  have hcast : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
  have hpt : (10 * s + a, 8 * s) =
      (4 * (2 : ℤ)^(m + 1) + (2 * s + a), 2 * (2 : ℤ)^(m + 1) + 2 * ((2 * 2^m : ℕ) : ℤ)) := by
    rw [hpowZ, hcast]
    exact Prod.ext (by ring) (by ring)
  change (10 * s + a, 8 * s) ∉ gen (6 * 2^m)
  rw [hpt, htime, row_b2u_2s (m := m + 1) (by omega) (2 * 2^m) (2 * s + a)
    (by rw [hcast]; omega) (by rw [hpowZ, hcast]; omega)]
  rw [hpowN, KnightPascal.row_pow (m + 1), hpowZ]
  omega

lemma row_b2u_neg_6s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a : ℤ)
    (ha_neg : a < -(u : ℤ)) (ha_hi : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + 2 * (u : ℤ)) ∉ gen (6 * 2^m + u) := by
  let s : ℤ := (2 : ℤ)^m
  have hs16 : 16 ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  change (10 * s + a, 8 * s + 2 * (u : ℤ)) ∉ gen (6 * 2^m + u)
  induction u generalizing a with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, neg_zero] at ha_neg ha_hi ⊢
    exact zero_6s_top_dead hm a (by omega) ha_neg
  | succ u ih =>
    rw [Nat.cast_add, Nat.cast_one] at ha_neg ha_hi ⊢
    rw [show 8 * s + 2 * ((u : ℤ) + 1) = 8 * s + (2 * (u : ℤ) + 2) by ring, ← Nat.add_assoc]
    have hold : (10 * s + a, 8 * s + (2 * (u : ℤ) + 2)) ∉ gen (6 * 2^m + u) :=
      upper_6s hm u a (2 * (u : ℤ) + 2) (by dsimp only [s] at hs16 ha_hi ⊢; omega) (by omega) (by omega)
    rw [KnightBits.birth_iff]
    rintro (h1 | hcard)
    · exact hold h1
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
      obtain ⟨hq_nbr, hq_gen⟩ := Finset.mem_filter.mp hq
      have hstep := (mem_nbrs' _ _).mp hq_nbr
      dsimp only at hstep
      let aq := q.1 - 10 * s
      let bq := q.2 - 8 * s
      have hq_eq : (10 * s + aq, 8 * s + bq) = q :=
        Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
      rw [← hq_eq] at hq_gen
      clear hcard hq hq_nbr hold hq_eq
      by_cases hhi : 2 * (u : ℤ) < bq
      · exact upper_6s hm u aq bq
          (by clear hq_gen; dsimp only [s, aq, bq] at hs16 ha_hi ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
          hhi
          (by clear hq_gen; dsimp only [aq, bq] at *; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
          hq_gen
      · have hbq_eq : bq = 2 * (u : ℤ) := by
          clear hq_gen
          dsimp only [bq] at hhi ⊢
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        rw [hbq_eq] at hq_gen
        exact ih aq
          (by clear hq_gen; dsimp only [aq, bq] at hbq_eq ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
          (by clear hq_gen; dsimp only [aq, bq] at hbq_eq ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega)
          hq_gen

lemma row_b2u_6s {m : ℕ} (hm : 4 ≤ m) (u : ℕ) (a : ℤ)
    (ha_lo : -(u : ℤ) ≤ a) (ha_hi : 2 * (u : ℤ) < 2 * (2 : ℤ)^m + a) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + 2 * (u : ℤ)) ∈ gen (6 * 2^m + u) ↔
      KnightPascal.Row u a := by
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hcast : ((6 * 2^m : ℕ) : ℤ) = 6 * (2 : ℤ)^m := by push_cast; ring
  apply row_b2u_of_shift hs16
  · intro a0 ha0
    by_cases h0 : a0 = 0
    · subst h0
      simp only [add_zero, iff_true]
      exact zero_6s_live
    · refine iff_of_false ?_ h0
      intro hmem
      have hsb := KnightBits.sum_bound hmem
      rw [hcast] at hsb
      dsimp only at hsb
      clear hmem
      omega
  · intro u0 a0 b0 hab0 hb0 ha0
    exact upper_6s hm u0 a0 b0 (by omega) hb0 ha0
  · intro u0 a0 _ hlt0 hba0
    exact row_b2u_neg_6s hm u0 a0 hlt0 hba0
  · exact ha_lo
  · exact ha_hi

lemma right_bridge_2s {m : ℕ} (hm : 5 ≤ m) {u : ℕ} (hu : u < 2^m) {a b : ℤ}
    (hb : 6 ≤ b) (hcone1 : 0 ≤ 2 * a - b) (hcone2 : 2 * a - b ≤ 17) :
    let s := (2 : ℤ)^m
    (4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + u) ↔
      (10 * s + a, 8 * s + b) ∈ gen (6 * 2^m + u) := by
  intro s
  have hg1 : Gates (2^(m + 1)) := KnightGate.gates (by omega) KnightGate.sound
  have hg2 : Gates (2^(m + 2)) := KnightGate.gates (by omega) KnightGate.sound
  have hs_pos : (0 : ℤ) < s := by dsimp only [s]; positivity
  have hpow1 : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpow2 : 4 * 2^m = 2^(m + 2) := by rw [pow_succ, pow_succ]; ring
  have htip1 : ∀ x y : ℤ, (x, y) + tip (2^(m + 1)) = (4 * s + x, 2 * s + y) := by
    intro x y
    unfold tip
    rw [← hpow1]
    push_cast
    dsimp only [s]
    exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
  have htip2 : ∀ x y : ℤ, (x, y) + tip (2^(m + 2)) = (8 * s + x, 4 * s + y) := by
    intro x y
    unfold tip
    rw [← hpow2]
    push_cast
    dsimp only [s]
    exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
  have e1 : (a, b) ∈ gen u ↔ (4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + u) := by
    have h := KnightUnguarded.copy_lt (n := m + 1) (by omega) hg1 u
      (by rw [← hpow1]; omega) (a, b) (by dsimp only; omega) (by dsimp only; omega)
    unfold Agree at h
    rw [htip1, ← hpow1] at h
    exact h
  have e2 : (a, b) ∈ gen u ↔ (b, a) ∈ gen u := gen_sw u b a
  have e3 : (b, a) ∈ gen u ↔ (4 * s + b, 2 * s + a) ∈ gen (2 * 2^m + u) := by
    have h := KnightUnguarded.copy_lt (n := m + 1) (by omega) hg1 u
      (by rw [← hpow1]; omega) (b, a)
      (by clear e1 e2; dsimp only; omega) (by clear e1 e2; dsimp only; omega)
    unfold Agree at h
    rw [htip1, ← hpow1] at h
    exact h
  have e4 : (4 * s + b, 2 * s + a) ∈ gen (2 * 2^m + u) ↔
      (2 * s + a, 4 * s + b) ∈ gen (2 * 2^m + u) :=
    gen_sw (2 * 2^m + u) (2 * s + a) (4 * s + b)
  have e5 : (2 * s + a, 4 * s + b) ∈ gen (2 * 2^m + u) ↔
      (10 * s + a, 8 * s + b) ∈ gen (6 * 2^m + u) := by
    have h := KnightUnguarded.copy_lt (n := m + 2) (by omega) hg2 (2 * 2^m + u)
      (by clear e1 e2 e3 e4; rw [← hpow2]; omega) (2 * s + a, 4 * s + b)
      (by clear e1 e2 e3 e4; dsimp only; omega) (by clear e1 e2 e3 e4; dsimp only; omega)
    unfold Agree at h
    rw [htip2, ← hpow2, show 4 * 2^m + (2 * 2^m + u) = 6 * 2^m + u by clear e1 e2 e3 e4 h; omega,
        show (8 * s + (2 * s + a), 4 * s + (4 * s + b)) = (10 * s + a, 8 * s + b) by
          exact Prod.ext (by ring) (by ring)] at h
    exact h
  exact e1.symm.trans (e2.trans (e3.trans (e4.trans e5)))

def seed2 : ℕ := 281479271677952
def seed6 : ℕ := 5192376086697341892868089873170432

private lemma casesList_0_32 {u v : ℕ} (h : (0, 32, u, v) ∈ KnightSeeds.casesList) :
    v = seed2 := by
  simp only [KnightSeeds.casesList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨_, _, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rfl
  all_goals contradiction

private lemma casesList_24_32_8 {u v : ℕ} (h : (24, 32, u, v) ∈ KnightSeeds.casesList)
    (h112 : v.testBit 112 = true) (h128 : v.testBit 128 = false) :
    v = seed6 := by
  simp only [KnightSeeds.casesList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ |
    ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exfalso; exact absurd h112 (by decide)
  · rfl
  · exfalso; exact absurd h128 (by decide)
  · exfalso; exact absurd h128 (by decide)

lemma seed2_ok {m : ℕ} (hm : 5 ≤ m) :
    Seed (2 * 2^m - 24) seed2 (2 * (2 : ℤ)^m - 72) (2 * (2 : ℤ)^m - 72) (2 * (2 : ℤ)^m + 64) := by
  have h64 : 64 ≤ (2 : ℕ)^(m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ m + 1)
  have hpowN : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpowZ : ((2^(m + 1) : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rw [pow_succ]; ring
  obtain ⟨u, v, hmem, _, hv⟩ := KnightSeeds.masks (n := m + 1) (e := 0) (by omega) (by decide) (Nat.zero_le _)
  rw [show min 0 24 = 0 by decide, show min (2^(m + 1) - 0) 32 = 32 by omega] at hmem
  have hv_eq := casesList_0_32 hmem
  subst hv_eq
  rw [hpowN]
  simpa only [Nat.add_zero, hpowZ, Nat.cast_zero, sub_zero] using hv

lemma seed6_ok {m : ℕ} (hm : 5 ≤ m) :
    Seed (4 * 2^m + 2 * 2^m - 24) seed6
      (2 * (2 : ℤ)^m - 72) (2 * (2 : ℤ)^m - 72) (2 * (2 : ℤ)^m + 64) := by
  have h64 : 64 ≤ (2 : ℕ)^(m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ m + 1)
  have hdvd32 : (2 : ℕ)^5 ∣ (2 : ℕ)^(m + 1) := pow_dvd_pow 2 (by omega : 5 ≤ m + 1)
  have hpow1 : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
  have hpow2 : 4 * 2^m = 2^(m + 2) := by rw [pow_succ, pow_succ]; ring
  have hcast1 : ((2^(m + 1) : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; rw [pow_succ]; ring
  have hcast2Z : ((2^(m + 2) : ℕ) : ℤ) = 4 * (2 : ℤ)^m := by push_cast; rw [pow_succ, pow_succ]; ring
  obtain ⟨u, v, hmem, _, hv⟩ := KnightSeeds.masks (n := m + 2) (e := 2^(m + 1))
    (by omega) (pow_dvd_pow 2 (by omega : 3 ≤ m + 1)) (by rw [← hpow1, ← hpow2]; omega)
  rw [show min (2^(m + 1)) 24 = 24 by omega,
      show min (2^(m + 2) - 2^(m + 1)) 32 = 32 by rw [← hpow1, ← hpow2]; omega] at hmem
  have hs16 : (16 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 4 ≤ m)
  have hmod32 : (2^(m + 1) - 24) % 2^5 = 8 := by omega
  have h112 : v.testBit 112 = true := by
    have hy := hv.2 (2 * (2 : ℤ)^m + 40)
      (by rw [hcast1, hcast2Z]; omega) (by rw [hcast1, hcast2Z]; omega)
    have hidx : (2 * (2 : ℤ)^m + 40 - (((2^(m + 2) : ℕ) : ℤ) - ((2^(m + 1) : ℕ) : ℤ) - 72)).toNat = 112 := by
      rw [hcast1, hcast2Z]; omega
    rw [hidx] at hy
    apply hy.mpr
    rw [show 2^(m + 2) + 2^(m + 1) - 24 = 2^(m + 2) + (2^(m + 1) - 24) by omega,
        KnightPascal.row_split (n := m + 2) (by rw [← hpow1, ← hpow2]; omega)]
    left
    rw [show 2 * (2 : ℤ)^m + 40 - (2 : ℤ)^(m + 2) = -(2 * (2 : ℤ)^m - 40) by
          rw [show (2 : ℤ)^(m + 2) = 4 * (2 : ℤ)^m by rw [pow_succ, pow_succ]; ring]; ring,
        KnightPascal.row_neg]
    have htimeZ : ((2^(m + 1) - 24 : ℕ) : ℤ) = 2 * (2 : ℤ)^m - 24 := by
      rw [Nat.cast_sub (by omega), hcast1]; rfl
    rw [show 2 * (2 : ℤ)^m - 40 = ((2^(m + 1) - 24 : ℕ) : ℤ) - 2 * ((8 : ℕ) : ℤ) by rw [htimeZ]; norm_num; ring,
        KnightPascal.row_index, KnightPascal.mask_low (n := 5) (by decide : 8 < 2^5), hmod32]
    rfl
  have h128 : v.testBit 128 = false := by
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    have hy := hv.2 (2 * (2 : ℤ)^m + 56)
      (by rw [hcast1, hcast2Z]; omega) (by rw [hcast1, hcast2Z]; omega)
    have hidx : (2 * (2 : ℤ)^m + 56 - (((2^(m + 2) : ℕ) : ℤ) - ((2^(m + 1) : ℕ) : ℤ) - 72)).toNat = 128 := by
      rw [hcast1, hcast2Z]; omega
    rw [hidx] at hy
    have hrow := hy.mp htrue
    rw [show 2^(m + 2) + 2^(m + 1) - 24 = 2^(m + 2) + (2^(m + 1) - 24) by omega,
        KnightPascal.row_split (n := m + 2) (by rw [← hpow1, ← hpow2]; omega)] at hrow
    have htimeZ : ((2^(m + 1) - 24 : ℕ) : ℤ) = 2 * (2 : ℤ)^m - 24 := by
      rw [Nat.cast_sub (by omega), hcast1]; rfl
    rcases hrow with hr1 | hr2
    · rw [show 2 * (2 : ℤ)^m + 56 - (2 : ℤ)^(m + 2) = -(2 * (2 : ℤ)^m - 56) by
            rw [show (2 : ℤ)^(m + 2) = 4 * (2 : ℤ)^m by rw [pow_succ, pow_succ]; ring]; ring,
          KnightPascal.row_neg,
          show 2 * (2 : ℤ)^m - 56 = ((2^(m + 1) - 24 : ℕ) : ℤ) - 2 * ((16 : ℕ) : ℤ) by rw [htimeZ]; norm_num; ring,
          KnightPascal.row_index, KnightPascal.mask_low (n := 5) (by decide : 16 < 2^5), hmod32] at hr1
      unfold KnightPascal.Mask at hr1
      exact absurd hr1 (by decide)
    · have hb := hr2.bounds
      rw [htimeZ, show (2 : ℤ)^(m + 2) = 4 * (2 : ℤ)^m by rw [pow_succ, pow_succ]; ring] at hb
      omega
  have hv_eq := casesList_24_32_8 hmem h112 h128
  subst hv_eq
  rw [hpow1, hpow2]
  convert hv using 1 <;> rw [hcast1, hcast2Z] <;> ring

lemma read_2s_band {m : ℕ} (hm : 5 ≤ m) {u : ℕ} (hu : u ≤ 13) {a b : ℤ}
    (hd0 : 0 ≤ 3 * (u : ℤ) - (a + b)) (hd : 3 * (u : ℤ) - (a + b) ≤ 14)
    (hy1 : -21 ≤ a - b) (hy2 : a - b ≤ 13)
    (hpar : (a + b) % 2 = (u : ℤ) % 2) :
    (KnightStrip.get (((KnightStrip.runTraceAux 2 false seed2 37).2.2)[13 - u]?.getD [])
      ((3 * (u : ℤ) - (a + b)) / 2).toNat).testBit (a - b + 72).toNat = true ↔
      (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u) := by
  have hread : KnightEval.readAtTr 2 24 seed2 (KnightStrip.runTraceAux 2 false seed2 37).2.2 (a, b) (u : ℤ) =
      (KnightStrip.get (((KnightStrip.runTraceAux 2 false seed2 37).2.2)[13 - u]?.getD [])
        ((3 * (u : ℤ) - (a + b)) / 2).toNat).testBit (a - b + 72).toNat := by
    unfold KnightEval.readAtTr
    simp only [KnightStrip.L, KnightStrip.Y, show (2 : ℕ) ≠ 1 by decide, if_false,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (1 : ℤ) + 2 = 3 by decide]
    rw [if_pos ⟨by omega, hd0⟩, if_pos (by omega : ((24 : ℤ) + (u : ℤ)).toNat ≤ 37)]
    rw [show 37 - ((24 : ℤ) + (u : ℤ)).toNat = 13 - u by omega]
  rw [← hread]
  have htr := KnightEval.readAtTr_eq (Or.inr rfl) 24 seed2 (a, b) (u : ℤ)
  simp only [show decide (24 < 24) = false by decide] at htr
  rw [htr]
  have h64 : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    omega
  have hw8 : 8 ∣ 2 * 2^m := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 2
  have hcast : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; ring
  have hok := KnightGate.readAt_ok (c := 2) (e := 0) (w := 2 * 2^m) (E := 24) (seed := seed2)
    (z := (a, b)) (i := (u : ℤ)) (Or.inr rfl) (by decide) hw8 (by omega)
    (by simpa only [Nat.add_zero, hcast, Nat.cast_zero, sub_zero] using seed2_ok hm)
    (by omega) (by omega)
    (by simp [KnightStrip.Y]; omega) (by simp [KnightStrip.Y]; omega)
    (by simp [KnightStrip.L]; omega) (by dsimp only; exact hpar)
  have hpt : ray 2 0 + (a, b) + tip (2 * 2^m) = (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) := by
    simp only [ray, tip, show (2 : ℕ) ≠ 1 by decide, if_false, hcast, Nat.cast_zero, mul_zero]
    exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
  rw [hpt] at hok
  exact hok.trans ⟨fun ⟨t, ht, hmem⟩ => by rwa [show 2 * 2^m + u = t by omega],
    fun hmem => ⟨2 * 2^m + u, by push_cast; ring, hmem⟩⟩

lemma read_6s_band {m : ℕ} (hm : 5 ≤ m) {u : ℕ} (hu : u ≤ 13) {a b : ℤ}
    (hd0 : 0 ≤ 3 * (u : ℤ) - (a + b)) (hd : 3 * (u : ℤ) - (a + b) ≤ 14)
    (hy1 : -21 ≤ a - b) (hy2 : a - b ≤ 13)
    (hpar : (a + b) % 2 = (u : ℤ) % 2) :
    (KnightStrip.get (((KnightStrip.runTraceAux 2 false seed6 37).2.2)[13 - u]?.getD [])
      ((3 * (u : ℤ) - (a + b)) / 2).toNat).testBit (a - b + 72).toNat = true ↔
      (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) := by
  have hread : KnightEval.readAtTr 2 24 seed6 (KnightStrip.runTraceAux 2 false seed6 37).2.2 (a, b) (u : ℤ) =
      (KnightStrip.get (((KnightStrip.runTraceAux 2 false seed6 37).2.2)[13 - u]?.getD [])
        ((3 * (u : ℤ) - (a + b)) / 2).toNat).testBit (a - b + 72).toNat := by
    unfold KnightEval.readAtTr
    simp only [KnightStrip.L, KnightStrip.Y, show (2 : ℕ) ≠ 1 by decide, if_false,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (1 : ℤ) + 2 = 3 by decide]
    rw [if_pos ⟨by omega, hd0⟩, if_pos (by omega : ((24 : ℤ) + (u : ℤ)).toNat ≤ 37)]
    rw [show 37 - ((24 : ℤ) + (u : ℤ)).toNat = 13 - u by omega]
  rw [← hread]
  have htr := KnightEval.readAtTr_eq (Or.inr rfl) 24 seed6 (a, b) (u : ℤ)
  simp only [show decide (24 < 24) = false by decide] at htr
  rw [htr]
  have h32 : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have he8 : 8 ∣ 2 * 2^m := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 2
  have hw8 : 8 ∣ 4 * 2^m := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 4
  have hc2 : ((2 * 2^m : ℕ) : ℤ) = 2 * (2 : ℤ)^m := by push_cast; ring
  have hc4 : ((4 * 2^m : ℕ) : ℤ) = 4 * (2 : ℤ)^m := by push_cast; ring
  have hok := KnightGate.readAt_ok (c := 2) (e := 2 * 2^m) (w := 4 * 2^m) (E := 24) (seed := seed6)
    (z := (a, b)) (i := (u : ℤ)) (Or.inr rfl) he8 hw8 (by omega)
    (by convert seed6_ok hm using 1 <;> rw [hc2, hc4] <;> ring)
    (by omega) (by omega)
    (by simp [KnightStrip.Y]; omega) (by simp [KnightStrip.Y]; omega)
    (by simp [KnightStrip.L]; omega) (by dsimp only; exact hpar)
  have hpt : ray 2 (2 * 2^m) + (a, b) + tip (4 * 2^m) = (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) := by
    simp only [ray, tip, show (2 : ℕ) ≠ 1 by decide, if_false, hc2, hc4]
    exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
  rw [hpt] at hok
  exact hok.trans ⟨fun ⟨t, ht, hmem⟩ => by rwa [show 6 * 2^m + u = t by omega],
    fun hmem => ⟨6 * 2^m + u, by push_cast; ring, hmem⟩⟩

def onesMask : ℕ → ℕ
  | 0 => 0
  | k + 1 => (onesMask k <<< 1) ||| 1

lemma onesMask_testBit (k i : ℕ) : (onesMask k).testBit i = decide (i < k) := by
  induction k generalizing i with
  | zero => simp [onesMask]
  | succ k ih =>
    rw [onesMask, Nat.testBit_or]
    cases i with
    | zero => simp
    | succ i =>
      have hone : (1 : ℕ).testBit (i + 1) = false := by
        by_contra ht
        simp only [Bool.not_eq_false] at ht
        have := (KnightBits.single 0 (i + 1)).mp ht
        omega
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : 1 ≤ i + 1), Bool.true_and,
          show i + 1 - 1 = i by omega, ih i, hone, Bool.or_false]
      exact decide_eq_decide.mpr (by omega)

def rangeMask (lo hi : ℕ) : ℕ :=
  (onesMask (hi - lo)) <<< lo

lemma rangeMask_testBit (lo hi i : ℕ) :
    (rangeMask lo hi).testBit i = decide (lo ≤ i ∧ i < hi) := by
  rw [rangeMask, Nat.testBit_shiftLeft, onesMask_testBit]
  by_cases h : lo ≤ i
  · rw [decide_eq_true h, Bool.true_and]
    exact decide_eq_decide.mpr (by omega)
  · rw [decide_eq_false h, Bool.false_and, eq_comm]
    exact decide_eq_false (by omega)

def setPt (rk rl ib : ℕ) (val : Bool) : ℕ × ℕ :=
  if ib < 72 then
    if !rk.testBit ib then
      let b := 1 <<< ib
      (rk ||| b, if val then rl ||| b else rl)
    else (rk, rl)
  else (rk, rl)

def setPtP (p : ℕ × ℕ) (ib : ℕ) (val : Bool) : ℕ × ℕ :=
  setPt p.1 p.2 ib val

def orRangeP (p : ℕ × ℕ) (lo hi : ℕ) : ℕ × ℕ :=
  (p.1 ||| rangeMask lo hi, p.2)

def RowOk (P : ℕ → Bool → Prop) (rk rl : ℕ) : Prop :=
  (∀ j, 72 ≤ j → rk.testBit j = false) ∧
  (∀ j, rl.testBit j = true → rk.testBit j = true) ∧
  (∀ j < 72, rk.testBit j = true → P j (rl.testBit j))

def RowOkP (P : ℕ → Bool → Prop) (p : ℕ × ℕ) : Prop :=
  RowOk P p.1 p.2

lemma rowOkP_zero (P : ℕ → Bool → Prop) : RowOkP P (0, 0) :=
  ⟨fun _ _ => Nat.zero_testBit _, fun _ h => h, fun _ _ h => by simp at h⟩

lemma orRangeFalse_ok {P : ℕ → Bool → Prop} {rk rl lo hi : ℕ}
    (h : RowOk P rk rl) (hhi : hi ≤ 72) (hP : ∀ j, lo ≤ j → j < hi → P j false) :
    RowOk P (rk ||| rangeMask lo hi) rl := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj hbit => ?_⟩
  · rw [Nat.testBit_or, h.1 j hj, rangeMask_testBit, decide_eq_false (by omega), Bool.or_false]
  · rw [Nat.testBit_or, h.2.1 j hj, Bool.true_or]
  · rw [Nat.testBit_or] at hbit
    by_cases hk : rk.testBit j = true
    · exact h.2.2 j hj hk
    · simp only [Bool.not_eq_true] at hk
      rw [hk, Bool.false_or, rangeMask_testBit, decide_eq_true_eq] at hbit
      have hrl : rl.testBit j = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        have := h.2.1 j htrue
        rw [hk] at this
        exact Bool.noConfusion this
      rw [hrl]
      exact hP j hbit.1 hbit.2

lemma orRangeP_ok {P : ℕ → Bool → Prop} {p : ℕ × ℕ} {lo hi : ℕ}
    (h : RowOkP P p) (hhi : hi ≤ 72) (hP : ∀ j, lo ≤ j → j < hi → P j false) :
    RowOkP P (orRangeP p lo hi) :=
  orRangeFalse_ok h hhi hP

lemma setPt_ok {P : ℕ → Bool → Prop} {rk rl ib : ℕ} {val : Bool}
    (h : RowOk P rk rl) (hv : ib < 72 → P ib val) :
    RowOk P (setPt rk rl ib val).1 (setPt rk rl ib val).2 := by
  unfold setPt
  by_cases hib : ib < 72
  · rw [if_pos hib]
    by_cases hrk : rk.testBit ib = false
    · have hnot : (!rk.testBit ib) = true := by rw [hrk]; rfl
      rw [if_pos hnot]
      dsimp only
      have hrl_ib : rl.testBit ib = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        have := h.2.1 ib htrue
        rw [hrk] at this
        exact Bool.noConfusion this
      have hsingle_ne : ∀ j, j ≠ ib → ((1 : ℕ) <<< ib).testBit j = false := by
        intro j hjne
        by_contra ht
        simp only [Bool.not_eq_false] at ht
        exact hjne ((KnightBits.single ib j).mp ht).symm
      have hsingle_eq : ((1 : ℕ) <<< ib).testBit ib = true := (KnightBits.single ib ib).mpr rfl
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj hbit => ?_⟩
      · rw [Nat.testBit_or, h.1 j hj, hsingle_ne j (by omega), Bool.or_false]
      · rw [Nat.testBit_or]
        by_cases heq : j = ib
        · subst heq; rw [hsingle_eq, Bool.or_true]
        · cases val
          · rw [h.2.1 j hj, Bool.true_or]
          · simp only [if_true, Nat.testBit_or, hsingle_ne j heq, Bool.or_false] at hj
            rw [h.2.1 j hj, Bool.true_or]
      · by_cases heq : j = ib
        · subst heq
          cases val
          · simp only [Bool.false_eq_true, if_false, hrl_ib]
            exact hv hib
          · simp only [if_true, Nat.testBit_or, hsingle_eq, Bool.or_true]
            exact hv hib
        · rw [Nat.testBit_or, hsingle_ne j heq, Bool.or_false] at hbit
          have hrl_eq : (if val = true then rl ||| 1 <<< ib else rl).testBit j = rl.testBit j := by
            cases val
            · rfl
            · simp only [if_true, Nat.testBit_or, hsingle_ne j heq, Bool.or_false]
          rw [hrl_eq]
          exact h.2.2 j hj hbit
    · simp only [Bool.not_eq_false] at hrk
      have hnot : (!rk.testBit ib) = false := by rw [hrk]; rfl
      rw [if_neg (by rw [hnot]; decide)]
      exact h
  · rw [if_neg hib]
    exact h

lemma setPtP_if_ok {P : ℕ → Bool → Prop} {p : ℕ × ℕ} (c : Bool) (ib : ℕ) (val : Bool)
    (h : RowOkP P p) (hv : c = true → ib < 72 → P ib val) :
    RowOkP P (if c then setPtP p ib val else p) := by
  by_cases hc : c = true
  · rw [if_pos hc]; exact setPt_ok h (hv hc)
  · rw [if_neg hc]; exact h

def interiorRow : ℕ := rangeMask 2 70
def evenRow0 : ℕ := KnightStrip.pack (fun ib => decide (2 ≤ ib ∧ ib < 70 ∧ ib % 2 = 1)) 72
def oddRow0  : ℕ := interiorRow ^^^ evenRow0

def buildRowsHi (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => buildRowsHi f k ((acc <<< 80) ||| f k)

lemma buildRowsHi_testBit (f : ℕ → ℕ) (hf : ∀ k, ∀ b, 80 ≤ b → (f k).testBit b = false)
    (n acc idx : ℕ) :
    (buildRowsHi f n acc).testBit idx =
      if idx / 80 < n then (f (idx / 80)).testBit (idx % 80)
      else acc.testBit (idx - n * 80) := by
  induction n generalizing acc with
  | zero => simp [buildRowsHi]
  | succ k ih =>
    rw [buildRowsHi, ih]
    by_cases hlt : idx / 80 < k
    · rw [if_pos hlt, if_pos (by omega : idx / 80 < k + 1)]
    · rw [if_neg hlt]
      by_cases heq : idx / 80 = k
      · rw [if_pos (by omega : idx / 80 < k + 1)]
        have hrem : idx - k * 80 = idx % 80 := by omega
        rw [hrem, Nat.testBit_or, Nat.testBit_shiftLeft,
            decide_eq_false (by omega : ¬ (80 ≤ idx % 80)), Bool.false_and, Bool.false_or, heq]
      · rw [if_neg (by omega : ¬ (idx / 80 < k + 1)), Nat.testBit_or,
            hf k _ (by omega : 80 ≤ idx - k * 80), Bool.or_false,
            Nat.testBit_shiftLeft, decide_eq_true (by omega : 80 ≤ idx - k * 80), Bool.true_and,
            show idx - k * 80 - 80 = idx - (k + 1) * 80 by omega]

def interiorMask : ℕ := buildRowsHi (fun ia => if 2 ≤ ia && ia < 74 then interiorRow else 0) 76 0
def evenParMask  : ℕ := buildRowsHi (fun ia => if 2 ≤ ia && ia < 74 then (if ia % 2 == 0 then evenRow0 else oddRow0) else 0) 76 0
def oddParMask   : ℕ := interiorMask ^^^ evenParMask

lemma interiorMask_testBit (ia ib : ℕ) (hia : ia < 76) (hib : ib < 80) :
    interiorMask.testBit (ia * 80 + ib) = decide (2 ≤ ia ∧ ia < 74 ∧ 2 ≤ ib ∧ ib < 70) := by
  unfold interiorMask
  rw [buildRowsHi_testBit _ (fun k b hb => by
    split_ifs
    · rw [interiorRow, rangeMask_testBit]; exact decide_eq_false (by omega)
    · exact Nat.zero_testBit b)]
  have hdiv : (ia * 80 + ib) / 80 = ia := by omega
  have hmod : (ia * 80 + ib) % 80 = ib := by omega
  rw [hdiv, hmod, if_pos hia]
  by_cases h1 : 2 ≤ ia ∧ ia < 74
  · have hc : (decide (2 ≤ ia) && decide (ia < 74)) = true := by simp [h1.1, h1.2]
    rw [if_pos hc, interiorRow, rangeMask_testBit]
    exact decide_eq_decide.mpr ⟨fun ⟨h2, h3⟩ => ⟨h1.1, h1.2, h2, h3⟩, fun ⟨_, _, h2, h3⟩ => ⟨h2, h3⟩⟩
  · have hc : (decide (2 ≤ ia) && decide (ia < 74)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact not_and_or.mp h1
    rw [if_neg (by rw [hc]; decide), Nat.zero_testBit, eq_comm]
    exact decide_eq_false (fun h => h1 ⟨h.1, h.2.1⟩)

lemma evenParMask_testBit (ia ib : ℕ) (hia : 2 ≤ ia ∧ ia < 74) (hib : 2 ≤ ib ∧ ib < 70) :
    evenParMask.testBit (ia * 80 + ib) = decide ((ia + ib) % 2 = 1) := by
  unfold evenParMask
  rw [buildRowsHi_testBit _ (fun k b hb => by
    split_ifs
    · rw [evenRow0]; by_contra ht; simp only [Bool.not_eq_false] at ht
      have := (KnightStrip.pack_ok _ 72 b).mp ht; omega
    · rw [oddRow0, Nat.testBit_xor, interiorRow, rangeMask_testBit, decide_eq_false (by omega),
          evenRow0]
      have hf : (KnightStrip.pack (fun ib => decide (2 ≤ ib ∧ ib < 70 ∧ ib % 2 = 1)) 72).testBit b = false := by
        by_contra ht; simp only [Bool.not_eq_false] at ht
        have := (KnightStrip.pack_ok _ 72 b).mp ht; omega
      rw [hf]; rfl
    · exact Nat.zero_testBit b)]
  have hdiv : (ia * 80 + ib) / 80 = ia := by omega
  have hmod : (ia * 80 + ib) % 80 = ib := by omega
  rw [hdiv, hmod, if_pos (by omega : ia < 76)]
  have hc : (decide (2 ≤ ia) && decide (ia < 74)) = true := by simp [hia.1, hia.2]
  rw [if_pos hc]
  have hev : evenRow0.testBit ib = decide (ib % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [evenRow0, KnightStrip.pack_ok, decide_eq_true_eq, decide_eq_true_eq]
    omega
  by_cases hia2 : ia % 2 = 0
  · rw [if_pos (beq_iff_eq.mpr hia2), hev]
    exact decide_eq_decide.mpr (by omega)
  · rw [if_neg (by rw [beq_iff_eq]; exact hia2), oddRow0, Nat.testBit_xor,
        interiorRow, rangeMask_testBit, decide_eq_true hib, hev]
    by_cases hib2 : ib % 2 = 1
    · rw [decide_eq_true hib2]; simp; omega
    · rw [decide_eq_false hib2]; simp; omega

def anyEightG (m : ℕ) : ℕ :=
  ((m >>> 82) ||| (m >>> 161) ||| (m <<< 78) ||| (m <<< 159) |||
   (m >>> 78) ||| (m >>> 159) ||| (m <<< 82) ||| (m <<< 161)) &&& interiorMask

def allEightG (m : ℕ) : ℕ :=
  interiorMask &&&
  (m >>> 82) &&& (m >>> 161) &&& (m <<< 78) &&& (m <<< 159) &&&
  (m >>> 78) &&& (m >>> 159) &&& (m <<< 82) &&& (m <<< 161)

def ge2Ex1EightG (m : ℕ) : ℕ × ℕ :=
  let s0 := m >>> 82
  let s1 := m >>> 161
  let s2 := m <<< 78
  let s3 := m <<< 159
  let s4 := m >>> 78
  let s5 := m >>> 159
  let s6 := m <<< 82
  let s7 := m <<< 161
  let a := s0 ||| s1 ||| s2 ||| s3 ||| s4 ||| s5 ||| s6 ||| s7
  let ge2 := (s0 &&& s1) ||| (s2 &&& s3) ||| (s4 &&& s5) ||| (s6 &&& s7) |||
             ((s0 ||| s1) &&& (s2 ||| s3)) ||| ((s4 ||| s5) &&& (s6 ||| s7)) |||
             ((s0 ||| s1 ||| s2 ||| s3) &&& (s4 ||| s5 ||| s6 ||| s7))
  (ge2 &&& interiorMask, (a ^^^ ge2) &&& interiorMask)

private lemma eight_bool_facts :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let a := b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7
      let ge2 := (b0 && b1) || (b2 && b3) || (b4 && b5) || (b6 && b7) ||
                 ((b0 || b1) && (b2 || b3)) || ((b4 || b5) && (b6 || b7)) ||
                 ((b0 || b1 || b2 || b3) && (b4 || b5 || b6 || b7))
      let cnt := b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat
      (ge2 = true ↔ 2 ≤ cnt) ∧ ((a ^^ ge2) = true ↔ cnt = 1) := by
  decide +kernel

def fillRowStep0 (u ia : ℕ) : ℕ × ℕ :=
  orRangeP (0, 0) (if ia < 3 * u + 62 then 3 * u + 62 - ia else 0) 72

def fillRowStep1 (side u ia : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if u == 0 then
    let ibA := 61 - ia
    let pA := if decide (ia ≤ 61) && decide (ia < ibA + 95) && decide (ibA + 31 < ia + 128) then
                setPtP p ibA (ia == 46 && ibA == 15) else p
    let pB := if decide (ia ≤ 60) then setPtP pA (60 - ia) false else pA
    let pC := if decide (ia ≤ 59) then setPtP pB (59 - ia) false else pB
    let pD := if decide (ia ≤ 57) then setPtP pC (57 - ia) false else pC
    let ibE := 58 - ia
    if (side == 2) && decide (ia ≤ 58) && decide (ia < ibE + 31) && decide (ibE + 31 < ia + 128) then
      setPtP pD ibE true else pD
  else p

def fillRowStep2 (side u ia : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if 2 * u < ia + 18 then
    let lo3 := max (2 * u + 16) (if side == 6 then 0 else (if ia < 60 then 60 - ia else 0))
    let pA := orRangeP p lo3 72
    let pB := if decide (ia ≤ 59) && decide (2 * u + 15 < 59 - ia) then setPtP pA (59 - ia) false else pA
    if decide (ia ≤ 57) && decide (2 * u + 15 < 57 - ia) then setPtP pB (57 - ia) false else pB
  else p

def fillRowStep3 (side c4 u ia : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if side == 2 then
    let lo4 := max (if 30 ≤ 3 * u + ia then 3 * u + ia - 30 else 0) (if ia < 60 then 60 - ia else 0)
    let hi4 := min 72 (if 3 * u ≤ ia + c4 then ia + c4 - 3 * u else 0)
    orRangeP p lo4 hi4
  else p

def fillRowStep4 (side u ia : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let ib5 := 2 * u + 15
  if decide (ib5 < 72) && decide (2 * u < ia + 18) then
    if decide (46 ≤ u + ia) && decide (ia ≤ u + 46) then
      let ua := u + 46 - ia
      setPtP p ib5 ((ua % 2 == 0) && ((ua / 2) &&& u == ua / 2))
    else if (side == 6) || decide (60 ≤ ia + ib5) || (ia + ib5 == 59) || (ia + ib5 == 57) then
      setPtP p ib5 false
    else p
  else p

def fillRowStep5 (side u ia : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if (side == 6) && decide (u ≤ 3) then
    let pA := if decide (3 * u + ia ≤ 44) && decide (44 < ia + 64) then setPtP p 13 (ia % 2 == 1) else p
    if decide (3 * u + ia ≤ 45) && decide (45 < ia + 64) then setPtP pA 14 false else pA
  else p

def fillSeedPts (band : KnightStrip.Band) (u ia : ℕ) : ℕ → (ℕ × ℕ) → ℕ × ℕ
  | 0, p => p
  | k + 1, p =>
    let d := 7 - k
    let ab := 3 * u + 61 - 2 * d
    let ib := ab - ia
    let p' :=
      if decide (ia ≤ ab) && decide (ib < 72) && decide (ib + 10 ≤ ia) && decide (ia ≤ ib + 44) then
        setPtP p ib ((KnightStrip.get band d).testBit (ia + 41 - ib))
      else p
    fillSeedPts band u ia k p'

def fillDirRowFast (side c4 : ℕ) (band : KnightStrip.Band) (u ia : ℕ) : ℕ × ℕ :=
  let p := fillRowStep5 side u ia
    (fillRowStep4 side u ia
      (fillRowStep3 side c4 u ia
        (fillRowStep2 side u ia
          (fillRowStep1 side u ia
            (fillRowStep0 u ia)))))
  if u ≤ 13 then fillSeedPts band u ia 8 p else p

def buildDirFastHi (side c4 : ℕ) (band : KnightStrip.Band) (u : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, accK, accL => (accK, accL)
  | ia + 1, accK, accL =>
    let r := fillDirRowFast side c4 band u ia
    buildDirFastHi side c4 band u ia ((accK <<< 80) ||| r.1) ((accL <<< 80) ||| r.2)

lemma buildDirFastHi_eq (side c4 : ℕ) (band : KnightStrip.Band) (u n accK accL : ℕ) :
    buildDirFastHi side c4 band u n accK accL =
      (buildRowsHi (fun ia => (fillDirRowFast side c4 band u ia).1) n accK,
       buildRowsHi (fun ia => (fillDirRowFast side c4 band u ia).2) n accL) := by
  induction n generalizing accK accL with
  | zero => rfl
  | succ ia ih =>
    rw [buildDirFastHi, ih]
    rfl

def stepGridDeduce (u pKn pLv ppLv : ℕ) : ℕ × ℕ :=
  if u = 0 then (0, 0)
  else
    let liveStay := pLv &&& interiorMask
    let kn1 := liveStay
    let lv1 := liveStay
    let deadPrev := (pKn ^^^ (pKn &&& pLv)) &&& interiorMask
    let wrongPar := if u % 2 = 0 then oddParMask else evenParMask
    let kn2 := kn1 ||| (deadPrev &&& wrongPar)
    let kn3 := kn2 ||| (if 2 ≤ u then deadPrev &&& anyEightG ppLv else 0)
    let pGe := ge2Ex1EightG pLv
    let kn4 := kn3 ||| (deadPrev &&& pGe.1)
    let all8 := (deadPrev &&& allEightG pKn) ^^^ ((deadPrev &&& allEightG pKn) &&& kn4)
    (kn4 ||| all8, lv1 ||| (all8 &&& pGe.2))

def stepGridFast (side c4 : ℕ) (band : KnightStrip.Band) (u : ℕ) (pKn pLv ppLv : ℕ) : ℕ × ℕ :=
  let p5 := stepGridDeduce u pKn pLv ppLv
  let d := buildDirFastHi side c4 band u 76 0 0
  (p5.1 ||| d.1, p5.2 ||| (d.2 ^^^ (d.2 &&& p5.1)))

def buildGridFastAux (side c4 : ℕ) (tr : List KnightStrip.Band) : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | _, 0, _, _, _ => []
  | u, rem + 1, pKn, pLv, ppLv =>
    let band := if u ≤ 13 then tr[13 - u]?.getD [] else []
    let kl := stepGridFast side c4 band u pKn pLv ppLv
    (kl.1, kl.2) :: buildGridFastAux side c4 tr (u + 1) rem kl.1 kl.2 pLv

def buildGridFast (side c4 seed len : ℕ) : List (ℕ × ℕ) :=
  let tr := (KnightStrip.runTraceAux 2 false seed 37).2.2
  buildGridFastAux side c4 tr 0 len 0 0 0

def grid2List  : List (ℕ × ℕ) := buildGridFast 2 97  seed2 27
def grid2List6 : List (ℕ × ℕ) := buildGridFast 2 225 seed2 27
def grid6List  : List (ℕ × ℕ) := buildGridFast 6 97  seed6 21

def LayerOk (t0 : ℕ) (vx vy : ℤ) (u : ℕ) (kn lv : ℕ) : Prop :=
  (∀ idx, lv.testBit idx = true → kn.testBit idx = true) ∧
  (∀ (ia : ℕ), ia < 76 → ∀ (ib : ℕ), ib < 72 →
    kn.testBit (ia * 80 + ib) = true →
      ((vx + ((ia : ℤ) - 46), vy + ((ib : ℤ) - 15)) ∈ gen (t0 + u) ↔
        lv.testBit (ia * 80 + ib) = true))

private lemma row_iff_ua (u ua : ℕ) (a : ℤ) (hua : (ua : ℤ) = (u : ℤ) - a) :
    KnightPascal.Row u a ↔ ((ua % 2 == 0) && (ua / 2 &&& u == ua / 2)) = true := by
  simp only [KnightPascal.Row, KnightPascal.Mask, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, ha⟩
    have h2i : ua = 2 * i := by omega
    exact ⟨by omega, by rw [show ua / 2 = i by omega]; exact hi⟩
  · rintro ⟨hev, hmask⟩
    exact ⟨ua / 2, hmask, by omega⟩

private lemma fillDirRowFast_true (side c4 : ℕ) (band : KnightStrip.Band) (u ia : ℕ) :
    RowOkP (fun _ _ => True) (fillDirRowFast side c4 band u ia) := by
  unfold fillDirRowFast
  let r0 := fillRowStep0 u ia
  let r1 := fillRowStep1 side u ia r0
  let r2 := fillRowStep2 side u ia r1
  let r3 := fillRowStep3 side c4 u ia r2
  let r4 := fillRowStep4 side u ia r3
  let r5 := fillRowStep5 side u ia r4
  change RowOkP (fun _ _ => True) (if u ≤ 13 then fillSeedPts band u ia 8 r5 else r5)
  have q0 : RowOkP (fun _ _ => True) r0 :=
    orRangeP_ok (rowOkP_zero _) le_rfl (fun _ _ _ => trivial)
  have q1 : RowOkP (fun _ _ => True) r1 := by
    dsimp only [r1, fillRowStep1]
    by_cases h : (u == 0) = true
    · rw [if_pos h]
      refine setPtP_if_ok _ _ _ (setPtP_if_ok _ _ _ (setPtP_if_ok _ _ _ (setPtP_if_ok _ _ _ (setPtP_if_ok _ _ _ q0 ?_) ?_) ?_) ?_) ?_ <;>
        exact fun _ _ => trivial
    · rw [if_neg h]; exact q0
  have q2 : RowOkP (fun _ _ => True) r2 := by
    dsimp only [r2, fillRowStep2]
    by_cases h : 2 * u < ia + 18
    · rw [if_pos h]
      refine setPtP_if_ok _ _ _ (setPtP_if_ok _ _ _ (orRangeP_ok q1 le_rfl (fun _ _ _ => trivial)) ?_) ?_ <;>
        exact fun _ _ => trivial
    · rw [if_neg h]; exact q1
  have q3 : RowOkP (fun _ _ => True) r3 := by
    dsimp only [r3, fillRowStep3]
    by_cases h : (side == 2) = true
    · rw [if_pos h]; exact orRangeP_ok q2 (Nat.min_le_left _ _) (fun _ _ _ => trivial)
    · rw [if_neg h]; exact q2
  have q4 : RowOkP (fun _ _ => True) r4 := by
    dsimp only [r4, fillRowStep4]
    by_cases h1 : (decide (2 * u + 15 < 72) && decide (2 * u < ia + 18)) = true
    · rw [if_pos h1]
      by_cases h2 : (decide (46 ≤ u + ia) && decide (ia ≤ u + 46)) = true
      · rw [if_pos h2]; exact setPt_ok q3 (fun _ => trivial)
      · rw [if_neg h2]; exact setPtP_if_ok _ _ _ q3 (fun _ _ => trivial)
    · rw [if_neg h1]; exact q3
  have q5 : RowOkP (fun _ _ => True) r5 := by
    dsimp only [r5, fillRowStep5]
    by_cases h : ((side == 6) && decide (u ≤ 3)) = true
    · rw [if_pos h]; refine setPtP_if_ok _ _ _ (setPtP_if_ok _ _ _ q4 ?_) ?_ <;> exact fun _ _ => trivial
    · rw [if_neg h]; exact q4
  by_cases hu13 : u ≤ 13
  · rw [if_pos hu13]
    have hfs : ∀ k p, RowOkP (fun _ _ => True) p → RowOkP (fun _ _ => True) (fillSeedPts band u ia k p) := by
      intro k; induction k with
      | zero => intro p hp; exact hp
      | succ k ih => intro p hp; rw [fillSeedPts]; exact ih _ (setPtP_if_ok _ _ _ hp (fun _ _ => trivial))
    exact hfs 8 r5 q5
  · rw [if_neg hu13]; exact q5

private lemma fillSeedPts_ok {m : ℕ} (hm : 5 ≤ m) (side : ℕ) (hside : side = 2 ∨ side = 6)
    (u ia : ℕ) (hu : u ≤ 13) (_hia : ia < 76) :
    let s := (2 : ℤ)^m
    let t0 := if side = 2 then 2 * 2^m else 6 * 2^m
    let vx := if side = 2 then 4 * s else 10 * s
    let vy := if side = 2 then 2 * s else 8 * s
    let seed := if side = 2 then seed2 else seed6
    let band := ((KnightStrip.runTraceAux 2 false seed 37).2.2)[13 - u]?.getD []
    let P (ib : ℕ) (val : Bool) : Prop :=
      ((vx + ((ia : ℤ) - 46), vy + ((ib : ℤ) - 15)) ∈ gen (t0 + u) ↔ val = true)
    ∀ k ≤ 8, ∀ p, RowOkP P p → RowOkP P (fillSeedPts band u ia k p) := by
  intro s t0 vx vy seed band P k hk
  induction k with
  | zero => intro p hp; exact hp
  | succ k ih =>
    intro p hp
    rw [fillSeedPts]
    apply ih (by omega)
    apply setPtP_if_ok _ _ _ hp
    intro hc _hib
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩
    dsimp only [P]
    let d := 7 - k
    have hd7 : d ≤ 7 := by omega
    have hdiv : ((3 * (u : ℤ) - (((ia : ℤ) - 46) + (((3 * u + 61 - 2 * d - ia : ℕ) : ℤ) - 15))) / 2).toNat = d := by
      dsimp only [d]; omega
    have hidx : (((ia : ℤ) - 46) - (((3 * u + 61 - 2 * d - ia : ℕ) : ℤ) - 15) + 72).toNat =
        ia + 41 - (3 * u + 61 - 2 * d - ia) := by
      dsimp only [d]; omega
    rcases hside with rfl | rfl
    · simp only [t0, vx, vy, seed, band, if_true]
      have hband := read_2s_band hm hu (a := (ia : ℤ) - 46) (b := ((3 * u + 61 - 2 * d - ia : ℕ) : ℤ) - 15)
        (by dsimp only [d]; omega) (by dsimp only [d]; omega)
        (by dsimp only [d] at c1 c2 c3 c4 ⊢; omega) (by dsimp only [d] at c1 c2 c3 c4 ⊢; omega)
        (by dsimp only [d] at c1 ⊢; omega)
      rw [hdiv, hidx] at hband
      exact hband.symm
    · simp only [t0, vx, vy, seed, band, show (6 : ℕ) ≠ 2 by decide, if_false]
      have hband := read_6s_band hm hu (a := (ia : ℤ) - 46) (b := ((3 * u + 61 - 2 * d - ia : ℕ) : ℤ) - 15)
        (by dsimp only [d]; omega) (by dsimp only [d]; omega)
        (by dsimp only [d] at c1 c2 c3 c4 ⊢; omega) (by dsimp only [d] at c1 c2 c3 c4 ⊢; omega)
        (by dsimp only [d] at c1 ⊢; omega)
      rw [hdiv, hidx] at hband
      exact hband.symm

lemma fillDirRowFast_ok {m : ℕ} (hm : 5 ≤ m) (side c4 : ℕ) (hside : side = 2 ∨ side = 6)
    (hc4 : (c4 : ℤ) + 31 ≤ 4 * (2 : ℤ)^m)
    (hneg6 : side = 6 → ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    (u ia : ℕ) (hia : ia < 76) :
    let s := (2 : ℤ)^m
    let t0 := if side = 2 then 2 * 2^m else 6 * 2^m
    let vx := if side = 2 then 4 * s else 10 * s
    let vy := if side = 2 then 2 * s else 8 * s
    let seed := if side = 2 then seed2 else seed6
    let tr := (KnightStrip.runTraceAux 2 false seed 37).2.2
    let band := if u ≤ 13 then tr[13 - u]?.getD [] else []
    let P (ib : ℕ) (val : Bool) : Prop :=
      ((vx + ((ia : ℤ) - 46), vy + ((ib : ℤ) - 15)) ∈ gen (t0 + u) ↔ val = true)
    RowOkP P (fillDirRowFast side c4 band u ia) := by
  intro s t0 vx vy seed tr band P
  have hs32 : (32 : ℤ) ≤ s := by
    dsimp only [s]; exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hs32N : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hm4 : 4 ≤ m := by omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by dsimp only [s]; push_cast; ring
  have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * s := by dsimp only [s]; push_cast; ring
  unfold fillDirRowFast
  let r0 := fillRowStep0 u ia
  let r1 := fillRowStep1 side u ia r0
  let r2 := fillRowStep2 side u ia r1
  let r3 := fillRowStep3 side c4 u ia r2
  let r4 := fillRowStep4 side u ia r3
  let r5 := fillRowStep5 side u ia r4
  change RowOkP P (if u ≤ 13 then fillSeedPts band u ia 8 r5 else r5)
  have hp0 : RowOkP P r0 := by
    dsimp only [r0, fillRowStep0]
    apply orRangeP_ok (rowOkP_zero P) le_rfl
    intro ib hlo _
    dsimp only [P]; simp only [Bool.false_eq_true, iff_false]
    intro hmem
    have hsb := KnightBits.sum_bound hmem
    rcases hside with rfl | rfl <;>
      simp only [t0, vx, vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false,
        Nat.cast_add, hcast2, hcast6] at hsb <;>
      (clear hmem; split_ifs at hlo <;> omega)
  have hp1 : RowOkP P r1 := by
    dsimp only [r1, fillRowStep1]
    by_cases hu0 : (u == 0) = true
    · rw [if_pos hu0]
      have hu : u = 0 := beq_iff_eq.mp hu0
      subst hu
      refine setPtP_if_ok _ _ _ ?_ ?_
      · refine setPtP_if_ok _ _ _ ?_ ?_
        · refine setPtP_if_ok _ _ _ ?_ ?_
          · refine setPtP_if_ok _ _ _ ?_ ?_
            · refine setPtP_if_ok _ _ _ hp0 ?_
              intro hc _
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              dsimp only [P]; rw [Nat.add_zero]
              rcases hside with rfl | rfl
              · simp only [t0, vx, vy, if_true]
                rw [zero_2s_sum0 ((ia : ℤ) - 46) (((61 - ia : ℕ) : ℤ) - 15) (by omega)
                  (by dsimp only [s] at hs32; omega) (by dsimp only [s] at hs32; omega)]
                simp only [Bool.and_eq_true, beq_iff_eq]; omega
              · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
                rw [zero_6s_sum0 ((ia : ℤ) - 46) (((61 - ia : ℕ) : ℤ) - 15) (by omega)
                  (by dsimp only [s] at hs32; omega) (by dsimp only [s] at hs32; omega)]
                simp only [Bool.and_eq_true, beq_iff_eq]; omega
            · intro hc _
              simp only [decide_eq_true_eq] at hc
              dsimp only [P]; rw [Nat.add_zero]; simp only [Bool.false_eq_true, iff_false]
              rcases hside with rfl | rfl
              · simp only [t0, vx, vy, if_true]
                exact KnightDiamond.no_diag_lag1 (by rw [hcast2]; dsimp only; omega)
              · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
                exact KnightDiamond.no_diag_lag1 (by rw [hcast6]; dsimp only; omega)
          · intro hc _
            simp only [decide_eq_true_eq] at hc
            dsimp only [P]; rw [Nat.add_zero]; simp only [Bool.false_eq_true, iff_false]
            rcases hside with rfl | rfl
            · simp only [t0, vx, vy, if_true]
              exact no_diag_lag24_even (by omega) (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 2)
                (Or.inl (by rw [hcast2]; dsimp only; omega))
            · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
              exact no_diag_lag24_even (by omega) (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 6)
                (Or.inl (by rw [hcast6]; dsimp only; omega))
        · intro hc _
          simp only [decide_eq_true_eq] at hc
          dsimp only [P]; rw [Nat.add_zero]; simp only [Bool.false_eq_true, iff_false]
          rcases hside with rfl | rfl
          · simp only [t0, vx, vy, if_true]
            exact no_diag_lag24_even (by omega) (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 2)
              (Or.inr (by rw [hcast2]; dsimp only; omega))
          · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
            exact no_diag_lag24_even (by omega) (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 6)
              (Or.inr (by rw [hcast6]; dsimp only; omega))
      · intro hc _
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩
        dsimp only [P]; rw [Nat.add_zero]; simp only [t0, vx, vy, if_true, iff_true]
        have hpowZ : (2 : ℤ)^(m + 1) = 2 * s := by dsimp only [s]; rw [pow_succ]; ring
        exact KnightBits.gen_le (by rw [pow_succ]; omega : 2^(m + 1) - 1 ≤ 2 * 2^m)
          (KnightDiamond.on_diag_prev (n := m + 1) (by omega) _
            (by rw [hpowZ]; dsimp only; omega)
            (by rw [hpowZ]; dsimp only; omega))
    · rw [if_neg hu0]; exact hp0
  have hp2 : RowOkP P r2 := by
    dsimp only [r2, fillRowStep2]
    by_cases h2u : 2 * u < ia + 18
    · rw [if_pos h2u]
      refine setPtP_if_ok _ _ _ ?_ ?_
      · refine setPtP_if_ok _ _ _ ?_ ?_
        · apply orRangeP_ok hp1 le_rfl
          intro ib hlo _
          dsimp only [P]; simp only [Bool.false_eq_true, iff_false]
          rcases hside with rfl | rfl
          · simp only [t0, vx, vy, if_true]
            simp only [show (2 == 6) = false by decide, Bool.false_eq_true, if_false] at hlo
            exact upper_2s hm4 u ((ia : ℤ) - 46) ((ib : ℤ) - 15)
              (by left; split_ifs at hlo <;> omega) (by split_ifs at hlo <;> omega)
              (by dsimp only [s] at hs32; omega)
          · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
            simp only [show (6 == 6) = true by decide, if_true] at hlo
            exact upper_6s hm4 u ((ia : ℤ) - 46) ((ib : ℤ) - 15)
              (by dsimp only [s] at hs32; omega) (by omega) (by dsimp only [s] at hs32; omega)
        · intro hc _
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          dsimp only [P]; simp only [Bool.false_eq_true, iff_false]
          rcases hside with rfl | rfl
          · simp only [t0, vx, vy, if_true]
            exact upper_2s hm4 u ((ia : ℤ) - 46) (((59 - ia : ℕ) : ℤ) - 15)
              (Or.inr (Or.inl (by omega))) (by omega) (by dsimp only [s] at hs32; omega)
          · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
            exact upper_6s hm4 u ((ia : ℤ) - 46) (((59 - ia : ℕ) : ℤ) - 15)
              (by dsimp only [s] at hs32; omega) (by omega) (by dsimp only [s] at hs32; omega)
      · intro hc _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        dsimp only [P]; simp only [Bool.false_eq_true, iff_false]
        rcases hside with rfl | rfl
        · simp only [t0, vx, vy, if_true]
          exact upper_2s hm4 u ((ia : ℤ) - 46) (((57 - ia : ℕ) : ℤ) - 15)
            (Or.inr (Or.inr (by omega))) (by omega) (by dsimp only [s] at hs32; omega)
        · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
          exact upper_6s hm4 u ((ia : ℤ) - 46) (((57 - ia : ℕ) : ℤ) - 15)
            (by dsimp only [s] at hs32; omega) (by omega) (by dsimp only [s] at hs32; omega)
    · rw [if_neg h2u]; exact hp1
  have hp3 : RowOkP P r3 := by
    dsimp only [r3, fillRowStep3]
    by_cases hs2 : (side == 2) = true
    · rw [if_pos hs2]
      have rfl_side : side = 2 := beq_iff_eq.mp hs2
      apply orRangeP_ok hp2 (Nat.min_le_left _ _)
      intro ib hlo hhi
      subst rfl_side
      dsimp only [P]; simp only [t0, vx, vy, if_true, Bool.false_eq_true, iff_false]
      rw [show 2 * 2^m = 2^(m + 1) by rw [pow_succ]; ring]
      exact KnightDiamond.d2_empty hm4 u ((ia : ℤ) - 46) ((ib : ℤ) - 15)
        (by left; split_ifs at hlo <;> omega)
        (by split_ifs at hlo <;> omega)
        (by split_ifs at hhi <;> omega)
    · rw [if_neg hs2]; exact hp2
  have hp4 : RowOkP P r4 := by
    dsimp only [r4, fillRowStep4]
    by_cases hc5 : (decide (2 * u + 15 < 72) && decide (2 * u < ia + 18)) = true
    · rw [if_pos hc5]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
      by_cases hband5 : (decide (46 ≤ u + ia) && decide (ia ≤ u + 46)) = true
      · rw [if_pos hband5]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hband5
        apply setPt_ok hp3
        intro _
        dsimp only [P]
        have hb_eq : ((2 * u + 15 : ℕ) : ℤ) - 15 = 2 * (u : ℤ) := by omega
        rw [hb_eq]
        rcases hside with rfl | rfl
        · simp only [t0, vx, vy, if_true]
          rw [row_b2u_2s hm4 u ((ia : ℤ) - 46) (by omega) (by dsimp only [s] at hs32; omega)]
          exact row_iff_ua u (u + 46 - ia) ((ia : ℤ) - 46) (by omega)
        · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
          rw [row_b2u_6s hm4 u ((ia : ℤ) - 46) (by omega) (by dsimp only [s] at hs32; omega)]
          exact row_iff_ua u (u + 46 - ia) ((ia : ℤ) - 46) (by omega)
      · rw [if_neg hband5]
        apply setPtP_if_ok _ _ _ hp3
        intro hor _
        dsimp only [P]; simp only [Bool.false_eq_true, iff_false]
        have hb_eq : ((2 * u + 15 : ℕ) : ℤ) - 15 = 2 * (u : ℤ) := by omega
        rw [hb_eq]
        by_cases hgt : u + 46 < ia
        · intro hmem
          have hsb := KnightBits.sum_bound hmem
          rcases hside with rfl | rfl <;>
            simp only [t0, vx, vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false,
              Nat.cast_add, hcast2, hcast6] at hsb <;>
            (clear hmem; omega)
        · have hlt : ia + u < 46 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hband5
            omega
          rcases hside with rfl | rfl
          · simp only [t0, vx, vy, if_true]
            simp only [show (2 == 6) = false by decide, Bool.false_or, Bool.or_eq_true,
              decide_eq_true_eq, beq_iff_eq] at hor
            rw [show 2 * 2^m = 2^(m + 1) by rw [pow_succ]; ring]
            exact KnightDiamond.d2_empty hm4 u ((ia : ℤ) - 46) (2 * (u : ℤ))
              (by omega) (by omega) (by dsimp only [s] at hs32; omega)
          · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
            exact row_b2u_neg_6s hm4 u ((ia : ℤ) - 46) (by omega) (by dsimp only [s] at hs32; omega)
    · rw [if_neg hc5]; exact hp3
  have hp5 : RowOkP P r5 := by
    dsimp only [r5, fillRowStep5]
    by_cases hs6 : ((side == 6) && decide (u ≤ 3)) = true
    · rw [if_pos hs6]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs6
      rcases hs6 with ⟨rfl, hu3⟩
      refine setPtP_if_ok _ _ _ ?_ ?_
      · refine setPtP_if_ok _ _ _ hp4 ?_
        intro hc _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        dsimp only [P]; simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
        rw [hneg6 rfl u hu3 ((ia : ℤ) - 46) (((13 : ℕ) : ℤ) - 15) (Or.inl (by omega))
          (by omega) (by omega)]
        simp only [beq_iff_eq]; omega
      · intro hc _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        dsimp only [P]; simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
        rw [hneg6 rfl u hu3 ((ia : ℤ) - 46) (((14 : ℕ) : ℤ) - 15) (Or.inr (by omega))
          (by omega) (by omega)]
        simp only [Bool.false_eq_true, iff_false]; rintro ⟨h, _⟩; omega
    · rw [if_neg hs6]; exact hp4
  by_cases hu13 : u ≤ 13
  · rw [if_pos hu13]
    have hband_eq : band = ((KnightStrip.runTraceAux 2 false seed 37).2.2)[13 - u]?.getD [] := by
      dsimp only [band, tr]; rw [if_pos hu13]
    rw [hband_eq]
    exact fillSeedPts_ok hm side hside u ia hu13 hia 8 le_rfl r5 hp5
  · rw [if_neg hu13]; exact hp5

private lemma stepGridDeduce_sound {m : ℕ} (hm : 5 ≤ m) (side : ℕ) (hside : side = 2 ∨ side = 6)
    (u pKn pLv ppLv : ℕ)
    (hPrev : 1 ≤ u → LayerOk (if side = 2 then 2 * 2^m else 6 * 2^m)
      (if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m)
      (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) (u - 1) pKn pLv)
    (hPrev2 : 2 ≤ u → ∀ (ia : ℕ), ia < 76 → ∀ (ib : ℕ), ib < 72 → ppLv.testBit (ia * 80 + ib) = true →
      ((if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m) + ((ia : ℤ) - 46),
       (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) + ((ib : ℤ) - 15)) ∈
        gen ((if side = 2 then 2 * 2^m else 6 * 2^m) + (u - 2))) :
    LayerOk (if side = 2 then 2 * 2^m else 6 * 2^m)
      (if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m)
      (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) u
      (stepGridDeduce u pKn pLv ppLv).1 (stepGridDeduce u pKn pLv ppLv).2 := by
  set s : ℤ := (2 : ℤ)^m
  set t0 : ℕ := if side = 2 then 2 * 2^m else 6 * 2^m
  set vx : ℤ := if side = 2 then 4 * s else 10 * s
  set vy : ℤ := if side = 2 then 2 * s else 8 * s
  unfold stepGridDeduce
  by_cases hu0 : u = 0
  · rw [if_pos hu0]
    exact ⟨fun _ h => h, fun _ _ _ _ h => by simp at h⟩
  · rw [if_neg hu0]
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have hvPrev : LayerOk t0 vx vy v pKn pLv := by
      simpa only [Nat.add_sub_cancel] using hPrev (by omega)
    dsimp only
    refine ⟨fun idx hlv => ?_, fun ia hia ib hib hkn => ?_⟩
    · simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Bool.or_eq_true, Bool.and_eq_true] at hlv ⊢
      rcases hlv with h1 | ⟨hall8, _⟩
      · left; left; left; left; exact h1
      · right; exact hall8
    · set idx := ia * 80 + ib
      have hint_eq : interiorMask.testBit idx = decide (2 ≤ ia ∧ ia < 74 ∧ 2 ≤ ib ∧ ib < 70) :=
        interiorMask_testBit ia ib hia (by omega)
      have hint_true : 2 ≤ ia ∧ ia < 74 ∧ 2 ≤ ib ∧ ib < 70 := by
        by_contra hnot
        have hif : interiorMask.testBit idx = false := by
          rw [hint_eq]; exact decide_eq_false hnot
        have hzero : (((pLv &&& interiorMask |||
            (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (if (v + 1) % 2 = 0 then oddParMask else evenParMask)) |||
            (if 2 ≤ v + 1 then (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& anyEightG ppLv else 0) |||
            (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (ge2Ex1EightG pLv).1) |||
            (((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn) ^^^
             ((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn &&&
              (((pLv &&& interiorMask |||
                (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (if (v + 1) % 2 = 0 then oddParMask else evenParMask)) |||
                (if 2 ≤ v + 1 then (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& anyEightG ppLv else 0)) |||
              (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (ge2Ex1EightG pLv).1)))).testBit idx = false := by
          split_ifs <;> simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hif]
        rw [hzero] at hkn
        exact Bool.noConfusion hkn
      have hint_b : interiorMask.testBit idx = true := by
        rw [hint_eq]; exact decide_eq_true hint_true
      let x := vx + ((ia : ℤ) - 46)
      let y := vy + ((ib : ℤ) - 15)
      change (x, y) ∈ gen (t0 + (v + 1)) ↔ _
      rw [← Nat.add_assoc]
      by_cases hplv : pLv.testBit idx = true
      · have hpkn : pKn.testBit idx = true := hvPrev.1 idx hplv
        have hmem_v : (x, y) ∈ gen (t0 + v) := (hvPrev.2 ia hia ib hib hpkn).mpr hplv
        have hmem_v1 : (x, y) ∈ gen (t0 + v + 1) := KnightBits.gen_le (Nat.le_succ _) hmem_v
        have hlv_out : ((pLv &&& interiorMask) |||
            ((((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn) ^^^
              ((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn &&&
               (((pLv &&& interiorMask |||
                 (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (if (v + 1) % 2 = 0 then oddParMask else evenParMask)) |||
                 (if 2 ≤ v + 1 then (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& anyEightG ppLv else 0)) |||
               (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (ge2Ex1EightG pLv).1))) &&& (ge2Ex1EightG pLv).2)).testBit idx = true := by
          rw [Nat.testBit_or, Nat.testBit_and, hplv, hint_b, Bool.true_and, Bool.true_or]
        exact iff_of_true hmem_v1 hlv_out
      simp only [Bool.not_eq_true] at hplv
      have hpkn : pKn.testBit idx = true := by
        by_contra hnotk
        simp only [Bool.not_eq_true] at hnotk
        have hzero : (((pLv &&& interiorMask |||
            (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (if (v + 1) % 2 = 0 then oddParMask else evenParMask)) |||
            (if 2 ≤ v + 1 then (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& anyEightG ppLv else 0) |||
            (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (ge2Ex1EightG pLv).1) |||
            (((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn) ^^^
             ((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn &&&
              (((pLv &&& interiorMask |||
                (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (if (v + 1) % 2 = 0 then oddParMask else evenParMask)) |||
                (if 2 ≤ v + 1 then (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& anyEightG ppLv else 0)) |||
              (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (ge2Ex1EightG pLv).1)))).testBit idx = false := by
          split_ifs <;> simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hplv, hnotk]
        rw [hzero] at hkn
        exact Bool.noConfusion hkn
      have hnot_v : (x, y) ∉ gen (t0 + v) := by
        rw [hvPrev.2 ia hia ib hib hpkn, hplv]; decide
      have hsh : ∀ M : ℕ,
          (M >>> 82).testBit idx = M.testBit ((ia + 1) * 80 + (ib + 2)) ∧
          (M >>> 161).testBit idx = M.testBit ((ia + 2) * 80 + (ib + 1)) ∧
          (M <<< 78).testBit idx = M.testBit ((ia - 1) * 80 + (ib + 2)) ∧
          (M <<< 159).testBit idx = M.testBit ((ia - 2) * 80 + (ib + 1)) ∧
          (M >>> 78).testBit idx = M.testBit ((ia + 1) * 80 + (ib - 2)) ∧
          (M >>> 159).testBit idx = M.testBit ((ia + 2) * 80 + (ib - 1)) ∧
          (M <<< 82).testBit idx = M.testBit ((ia - 1) * 80 + (ib - 2)) ∧
          (M <<< 161).testBit idx = M.testBit ((ia - 2) * 80 + (ib - 1)) := by
        intro M
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Nat.testBit_shiftRight, show 82 + idx = (ia + 1) * 80 + (ib + 2) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftRight, show 161 + idx = (ia + 2) * 80 + (ib + 1) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp only [idx]; omega : 78 ≤ idx), Bool.true_and,
              show idx - 78 = (ia - 1) * 80 + (ib + 2) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp only [idx]; omega : 159 ≤ idx), Bool.true_and,
              show idx - 159 = (ia - 2) * 80 + (ib + 1) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftRight, show 78 + idx = (ia + 1) * 80 + (ib - 2) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftRight, show 159 + idx = (ia + 2) * 80 + (ib - 1) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp only [idx]; omega : 82 ≤ idx), Bool.true_and,
              show idx - 82 = (ia - 1) * 80 + (ib - 2) by dsimp only [idx]; omega]
        · rw [Nat.testBit_shiftLeft, decide_eq_true (by dsimp only [idx]; omega : 161 ≤ idx), Bool.true_and,
              show idx - 161 = (ia - 2) * 80 + (ib - 1) by dsimp only [idx]; omega]
      set kn4 := ((pLv &&& interiorMask |||
          (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (if (v + 1) % 2 = 0 then oddParMask else evenParMask)) |||
          (if 2 ≤ v + 1 then (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& anyEightG ppLv else 0)) |||
        (pKn ^^^ pKn &&& pLv) &&& interiorMask &&& (ge2Ex1EightG pLv).1
      by_cases hkn4 : kn4.testBit idx = true
      · have hlv_false : ((pLv &&& interiorMask) |||
            ((((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn) ^^^
              ((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn &&& kn4)) &&&
             (ge2Ex1EightG pLv).2)).testBit idx = false := by
          simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hplv, hkn4]
        rw [hlv_false]
        simp only [Bool.false_eq_true, iff_false]
        have hclauses :
            (if (v + 1) % 2 = 0 then oddParMask else evenParMask).testBit idx = true ∨
            (2 ≤ v + 1 ∧ (anyEightG ppLv).testBit idx = true) ∨
            (ge2Ex1EightG pLv).1.testBit idx = true := by
          dsimp only [kn4] at hkn4
          by_cases hv2 : 2 ≤ v + 1
          · rw [if_pos hv2] at hkn4
            simp only [Nat.testBit_or, Nat.testBit_and, hplv, Bool.false_and, Bool.false_or,
              Bool.or_eq_true, Bool.and_eq_true] at hkn4
            rcases hkn4 with (⟨_, hw⟩ | ⟨_, hany⟩) | ⟨_, hge2⟩
            · exact Or.inl hw
            · exact Or.inr (Or.inl ⟨hv2, hany⟩)
            · exact Or.inr (Or.inr hge2)
          · rw [if_neg hv2] at hkn4
            simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, hplv, Bool.false_and, Bool.false_or,
              Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at hkn4
            rcases hkn4 with ⟨_, hw⟩ | ⟨_, hge2⟩
            · exact Or.inl hw
            · exact Or.inr (Or.inr hge2)
        rcases hclauses with hwrong | ⟨hv2, hany⟩ | hge2
        · intro hmem1
          have htpos : 0 < t0 + v + 1 := by omega
          have hborn : KnightBits.Born (t0 + v + 1) (x, y) :=
            (KnightBits.born_front htpos).mpr (Finset.mem_sdiff.mpr ⟨hmem1, hnot_v⟩)
          have hpar := KnightBits.born_parity hborn
          dsimp only [x, y] at hpar
          have hev_t0 : (t0 : ℤ) % 2 = 0 := by
            rcases hside with rfl | rfl <;>
              simp only [t0, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;>
              push_cast <;> omega
          have hev_vxy : (vx + vy) % 2 = 0 := by
            rcases hside with rfl | rfl <;>
              simp only [vx, vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;> omega
          have hepm := evenParMask_testBit ia ib ⟨hint_true.1, hint_true.2.1⟩ ⟨hint_true.2.2.1, hint_true.2.2.2⟩
          by_cases huv2 : (v + 1) % 2 = 0
          · rw [if_pos huv2, oddParMask, Nat.testBit_xor, hint_b, hepm] at hwrong
            have : (ia + ib) % 2 ≠ 1 := by
              intro h1; rw [decide_eq_true h1] at hwrong; exact Bool.noConfusion hwrong
            clear hmem1 hborn hnot_v hvPrev hPrev hPrev2
            omega
          · rw [if_neg huv2, hepm, decide_eq_true_eq] at hwrong
            clear hmem1 hborn hnot_v hvPrev hPrev hPrev2
            omega
        · unfold anyEightG at hany
          rw [Nat.testBit_and, hint_b, Bool.and_true] at hany
          simp only [Nat.testBit_or, (hsh ppLv).1, (hsh ppLv).2.1, (hsh ppLv).2.2.1,
            (hsh ppLv).2.2.2.1, (hsh ppLv).2.2.2.2.1, (hsh ppLv).2.2.2.2.2.1,
            (hsh ppLv).2.2.2.2.2.2.1, (hsh ppLv).2.2.2.2.2.2.2, Bool.or_eq_true] at hany
          have hsub : t0 + (v + 1 - 2) = (t0 + v) - 1 := by
            have : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
            rcases hside with rfl | rfl <;> simp only [t0, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;> omega
          have hlock : Locked (t0 + v) (x, y) := by
            right
            have hp2 := hPrev2 hv2
            rcases hany with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
            · refine ⟨(x + 1, y + 2), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia + 1) (by omega) (ib + 2) (by omega) h0
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> push_cast <;> omega
            · refine ⟨(x + 2, y + 1), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia + 2) (by omega) (ib + 1) (by omega) h1
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> push_cast <;> omega
            · refine ⟨(x - 1, y + 2), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia - 1) (by omega) (ib + 2) (by omega) h2
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> omega
            · refine ⟨(x - 2, y + 1), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia - 2) (by omega) (ib + 1) (by omega) h3
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> omega
            · refine ⟨(x + 1, y - 2), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia + 1) (by omega) (ib - 2) (by omega) h4
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> omega
            · refine ⟨(x + 2, y - 1), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia + 2) (by omega) (ib - 1) (by omega) h5
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> omega
            · refine ⟨(x - 1, y - 2), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia - 1) (by omega) (ib - 2) (by omega) h6
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> omega
            · refine ⟨(x - 2, y - 1), by rw [mem_nbrs']; dsimp only; omega, ?_⟩
              have hg := hp2 (ia - 2) (by omega) (ib - 1) (by omega) h7
              rw [hsub] at hg; convert hg using 1; dsimp only [x, y, vx, vy, s]; ext <;> omega
          have ht0_pos : 0 < t0 + v := by
            have : 32 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
            rcases hside with rfl | rfl <;> simp only [t0, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;> omega
          rw [KnightSettle.stable ht0_pos (Nat.le_succ _) hlock]
          exact hnot_v
        · unfold ge2Ex1EightG at hge2
          dsimp only at hge2
          rw [Nat.testBit_and, hint_b, Bool.and_true] at hge2
          simp only [Nat.testBit_or, Nat.testBit_and, (hsh pLv).1, (hsh pLv).2.1, (hsh pLv).2.2.1,
            (hsh pLv).2.2.2.1, (hsh pLv).2.2.2.2.1, (hsh pLv).2.2.2.2.2.1,
            (hsh pLv).2.2.2.2.2.2.1, (hsh pLv).2.2.2.2.2.2.2] at hge2
          have hcnt2 := (eight_bool_facts
            (pLv.testBit ((ia + 1) * 80 + (ib + 2)))
            (pLv.testBit ((ia + 2) * 80 + (ib + 1)))
            (pLv.testBit ((ia - 1) * 80 + (ib + 2)))
            (pLv.testBit ((ia - 2) * 80 + (ib + 1)))
            (pLv.testBit ((ia + 1) * 80 + (ib - 2)))
            (pLv.testBit ((ia + 2) * 80 + (ib - 1)))
            (pLv.testBit ((ia - 1) * 80 + (ib - 2)))
            (pLv.testBit ((ia - 2) * 80 + (ib - 1)))).1.mp hge2
          have hle_alive : ∀ ia' ib' : ℕ, ia' < 76 → ib' < 72 →
              ∀ qx qy : ℤ, qx = vx + ((ia' : ℤ) - 46) → qy = vy + ((ib' : ℤ) - 15) →
              (pLv.testBit (ia' * 80 + ib')).toNat ≤ (KnightPacked.alive (t0 + v) (qx, qy)).toNat := by
            intro ia' ib' hia' hib' qx qy hqx hqy
            cases hbit : pLv.testBit (ia' * 80 + ib')
            · simp
            · have hk' := hvPrev.1 _ hbit
              have hm' := (hvPrev.2 ia' hia' ib' hib' hk').mpr hbit
              rw [← hqx, ← hqy] at hm'
              simp [KnightPacked.alive, hm']
          have l0 := hle_alive (ia + 1) (ib + 2) (by omega) (by omega) (x + 1) (y + 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l1 := hle_alive (ia + 2) (ib + 1) (by omega) (by omega) (x + 2) (y + 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l2 := hle_alive (ia - 1) (ib + 2) (by omega) (by omega) (x - 1) (y + 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l3 := hle_alive (ia - 2) (ib + 1) (by omega) (by omega) (x - 2) (y + 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l4 := hle_alive (ia + 1) (ib - 2) (by omega) (by omega) (x + 1) (y - 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l5 := hle_alive (ia + 2) (ib - 1) (by omega) (by omega) (x + 2) (y - 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l6 := hle_alive (ia - 1) (ib - 2) (by omega) (by omega) (x - 1) (y - 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have l7 := hle_alive (ia - 2) (ib - 1) (by omega) (by omega) (x - 2) (y - 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
          have hcard_ge2 : 2 ≤ ((nbrs (x, y)).filter (· ∈ gen (t0 + v))).card := by
            rw [KnightPacked.nbCount]
            omega
          rw [KnightBits.birth_iff]
          rintro (h1 | h1)
          · exact hnot_v h1
          · clear hnot_v hvPrev hPrev hPrev2; omega
      · simp only [Bool.not_eq_true] at hkn4
        have hall8 : (allEightG pKn).testBit idx = true := by
          change (kn4 ||| (((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn) ^^^
            ((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn &&& kn4))).testBit idx = true at hkn
          simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hkn4, hplv, hpkn, hint_b] at hkn
          simpa using hkn
        have hlv_simp : ((pLv &&& interiorMask) |||
            ((((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn) ^^^
              ((pKn ^^^ pKn &&& pLv) &&& interiorMask &&& allEightG pKn &&& kn4)) &&&
             (ge2Ex1EightG pLv).2)).testBit idx = (ge2Ex1EightG pLv).2.testBit idx := by
          simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hplv, hpkn, hint_b, hall8, hkn4]
        rw [hlv_simp]
        unfold allEightG at hall8
        simp only [Nat.testBit_and, hint_b, (hsh pKn).1, (hsh pKn).2.1, (hsh pKn).2.2.1,
          (hsh pKn).2.2.2.1, (hsh pKn).2.2.2.2.1, (hsh pKn).2.2.2.2.2.1,
          (hsh pKn).2.2.2.2.2.2.1, (hsh pKn).2.2.2.2.2.2.2, Bool.and_eq_true] at hall8
        rcases hall8 with ⟨⟨⟨⟨⟨⟨⟨⟨_, k0⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩
        have heq_alive : ∀ ia' ib' : ℕ, ia' < 76 → ib' < 72 →
            pKn.testBit (ia' * 80 + ib') = true →
            ∀ qx qy : ℤ, qx = vx + ((ia' : ℤ) - 46) → qy = vy + ((ib' : ℤ) - 15) →
            pLv.testBit (ia' * 80 + ib') = KnightPacked.alive (t0 + v) (qx, qy) := by
          intro ia' ib' hia' hib' hk' qx qy hqx hqy
          apply Bool.eq_iff_iff.mpr
          rw [← hvPrev.2 ia' hia' ib' hib' hk', ← hqx, ← hqy, KnightPacked.alive, decide_eq_true_eq]
        have e0 := heq_alive (ia + 1) (ib + 2) (by omega) (by omega) k0 (x + 1) (y + 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e1 := heq_alive (ia + 2) (ib + 1) (by omega) (by omega) k1 (x + 2) (y + 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e2 := heq_alive (ia - 1) (ib + 2) (by omega) (by omega) k2 (x - 1) (y + 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e3 := heq_alive (ia - 2) (ib + 1) (by omega) (by omega) k3 (x - 2) (y + 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e4 := heq_alive (ia + 1) (ib - 2) (by omega) (by omega) k4 (x + 1) (y - 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e5 := heq_alive (ia + 2) (ib - 1) (by omega) (by omega) k5 (x + 2) (y - 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e6 := heq_alive (ia - 1) (ib - 2) (by omega) (by omega) k6 (x - 1) (y - 2) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        have e7 := heq_alive (ia - 2) (ib - 1) (by omega) (by omega) k7 (x - 2) (y - 1) (by dsimp only [x]; omega) (by dsimp only [y]; omega)
        unfold ge2Ex1EightG
        dsimp only
        rw [Nat.testBit_and, hint_b, Bool.and_true]
        simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
          (hsh pLv).1, (hsh pLv).2.1, (hsh pLv).2.2.1, (hsh pLv).2.2.2.1,
          (hsh pLv).2.2.2.2.1, (hsh pLv).2.2.2.2.2.1, (hsh pLv).2.2.2.2.2.2.1, (hsh pLv).2.2.2.2.2.2.2]
        rw [(eight_bool_facts
          (pLv.testBit ((ia + 1) * 80 + (ib + 2)))
          (pLv.testBit ((ia + 2) * 80 + (ib + 1)))
          (pLv.testBit ((ia - 1) * 80 + (ib + 2)))
          (pLv.testBit ((ia - 2) * 80 + (ib + 1)))
          (pLv.testBit ((ia + 1) * 80 + (ib - 2)))
          (pLv.testBit ((ia + 2) * 80 + (ib - 1)))
          (pLv.testBit ((ia - 1) * 80 + (ib - 2)))
          (pLv.testBit ((ia - 2) * 80 + (ib - 1)))).2]
        rw [e0, e1, e2, e3, e4, e5, e6, e7, ← KnightPacked.nbCount,
            KnightBits.birth_iff, or_iff_right hnot_v]

lemma stepGridFast_sound {m : ℕ} (hm : 5 ≤ m) (side c4 : ℕ) (hside : side = 2 ∨ side = 6)
    (hc4 : (c4 : ℤ) + 31 ≤ 4 * (2 : ℤ)^m)
    (hneg6 : side = 6 → ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    (u pKn pLv ppLv : ℕ)
    (hPrev : 1 ≤ u → LayerOk (if side = 2 then 2 * 2^m else 6 * 2^m)
      (if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m)
      (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) (u - 1) pKn pLv)
    (hPrev2 : 2 ≤ u → ∀ (ia : ℕ), ia < 76 → ∀ (ib : ℕ), ib < 72 → ppLv.testBit (ia * 80 + ib) = true →
      ((if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m) + ((ia : ℤ) - 46),
       (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) + ((ib : ℤ) - 15)) ∈
        gen ((if side = 2 then 2 * 2^m else 6 * 2^m) + (u - 2))) :
    let s := (2 : ℤ)^m
    let t0 := if side = 2 then 2 * 2^m else 6 * 2^m
    let vx := if side = 2 then 4 * s else 10 * s
    let vy := if side = 2 then 2 * s else 8 * s
    let seed := if side = 2 then seed2 else seed6
    let tr := (KnightStrip.runTraceAux 2 false seed 37).2.2
    let band := if u ≤ 13 then tr[13 - u]?.getD [] else []
    let kl := stepGridFast side c4 band u pKn pLv ppLv
    LayerOk t0 vx vy u kl.1 kl.2 := by
  intro s t0 vx vy seed tr band kl
  have hded := stepGridDeduce_sound hm side hside u pKn pLv ppLv hPrev hPrev2
  have hdir_row : ∀ (ia : ℕ), ia < 76 → RowOk
      (fun ib val => (vx + ((ia : ℤ) - 46), vy + ((ib : ℤ) - 15)) ∈ gen (t0 + u) ↔ val = true)
      (fillDirRowFast side c4 band u ia).1 (fillDirRowFast side c4 band u ia).2 :=
    fun ia hia => fillDirRowFast_ok hm side c4 hside hc4 hneg6 u ia hia
  have hboundK : ∀ (ia b : ℕ), 80 ≤ b → (fillDirRowFast side c4 band u ia).1.testBit b = false :=
    fun ia b _ => (fillDirRowFast_true side c4 band u ia).1 b (by omega)
  have hboundL : ∀ (ia b : ℕ), 80 ≤ b → (fillDirRowFast side c4 band u ia).2.testBit b = false := by
    intro ia b hb
    by_contra hlt
    simp only [Bool.not_eq_false] at hlt
    have hk := (fillDirRowFast_true side c4 band u ia).2.1 b hlt
    rw [hboundK ia b hb] at hk
    exact Bool.noConfusion hk
  have hd_impl : ∀ idx, (buildDirFastHi side c4 band u 76 0 0).2.testBit idx = true →
      (buildDirFastHi side c4 band u 76 0 0).1.testBit idx = true := by
    intro idx hdl
    rw [buildDirFastHi_eq] at hdl ⊢
    dsimp only at hdl ⊢
    rw [buildRowsHi_testBit _ hboundL] at hdl
    rw [buildRowsHi_testBit _ hboundK]
    by_cases h76 : idx / 80 < 76
    · rw [if_pos h76] at hdl ⊢
      exact (hdir_row (idx / 80) h76).2.1 (idx % 80) hdl
    · rw [if_neg h76, Nat.zero_testBit] at hdl
      exact Bool.noConfusion hdl
  dsimp only [kl, stepGridFast]
  refine ⟨fun idx hlv => ?_, fun ia hia ib hib hkn => ?_⟩
  · rw [Nat.testBit_or] at hlv ⊢
    rcases Bool.or_eq_true_iff.mp hlv with h1 | h2
    · rw [hded.1 idx h1, Bool.true_or]
    · rw [Nat.testBit_xor, Nat.testBit_and] at h2
      have hdl : (buildDirFastHi side c4 band u 76 0 0).2.testBit idx = true := by
        cases h : (buildDirFastHi side c4 band u 76 0 0).2.testBit idx
        · rw [h] at h2; simp at h2
        · rfl
      rw [hd_impl idx hdl, Bool.or_true]
  · set idx := ia * 80 + ib
    by_cases hkn5 : (stepGridDeduce u pKn pLv ppLv).1.testBit idx = true
    · have hlv_eq : ((stepGridDeduce u pKn pLv ppLv).2 |||
          ((buildDirFastHi side c4 band u 76 0 0).2 ^^^
           ((buildDirFastHi side c4 band u 76 0 0).2 &&& (stepGridDeduce u pKn pLv ppLv).1))).testBit idx =
          (stepGridDeduce u pKn pLv ppLv).2.testBit idx := by
        simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hkn5]
      rw [hlv_eq]
      exact hded.2 ia hia ib hib hkn5
    · simp only [Bool.not_eq_true] at hkn5
      have hlv5 : (stepGridDeduce u pKn pLv ppLv).2.testBit idx = false := by
        by_contra ht
        simp only [Bool.not_eq_false] at ht
        have := hded.1 idx ht
        rw [hkn5] at this
        exact Bool.noConfusion this
      rw [Nat.testBit_or, hkn5, Bool.false_or] at hkn
      have hlv_eq : ((stepGridDeduce u pKn pLv ppLv).2 |||
          ((buildDirFastHi side c4 band u 76 0 0).2 ^^^
           ((buildDirFastHi side c4 band u 76 0 0).2 &&& (stepGridDeduce u pKn pLv ppLv).1))).testBit idx =
          (buildDirFastHi side c4 band u 76 0 0).2.testBit idx := by
        simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hkn5, hlv5]
      rw [hlv_eq]
      rw [buildDirFastHi_eq] at hkn ⊢
      dsimp only at hkn ⊢
      rw [buildRowsHi_testBit _ hboundK] at hkn
      rw [buildRowsHi_testBit _ hboundL]
      have hdiv : idx / 80 = ia := by dsimp only [idx]; omega
      have hmod : idx % 80 = ib := by dsimp only [idx]; omega
      rw [hdiv, hmod, if_pos hia] at hkn ⊢
      exact (hdir_row ia hia).2.2 ib hib hkn

private lemma buildGridFastAux_sound {m : ℕ} (hm : 5 ≤ m) (side c4 : ℕ) (hside : side = 2 ∨ side = 6)
    (hc4 : (c4 : ℤ) + 31 ≤ 4 * (2 : ℤ)^m)
    (hneg6 : side = 6 → ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    (rem u pKn pLv ppLv : ℕ)
    (hPrev : 1 ≤ u → LayerOk (if side = 2 then 2 * 2^m else 6 * 2^m)
      (if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m)
      (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) (u - 1) pKn pLv)
    (hPrev2 : 2 ≤ u → ∀ (ia : ℕ), ia < 76 → ∀ (ib : ℕ), ib < 72 → ppLv.testBit (ia * 80 + ib) = true →
      ((if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m) + ((ia : ℤ) - 46),
       (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) + ((ib : ℤ) - 15)) ∈
        gen ((if side = 2 then 2 * 2^m else 6 * 2^m) + (u - 2)))
    (k : ℕ) (hk : k < rem) :
    LayerOk (if side = 2 then 2 * 2^m else 6 * 2^m)
      (if side = 2 then 4 * (2 : ℤ)^m else 10 * (2 : ℤ)^m)
      (if side = 2 then 2 * (2 : ℤ)^m else 8 * (2 : ℤ)^m) (u + k)
      ((buildGridFastAux side c4 ((KnightStrip.runTraceAux 2 false (if side = 2 then seed2 else seed6) 37).2.2) u rem pKn pLv ppLv).getD k (0, 0)).1
      ((buildGridFastAux side c4 ((KnightStrip.runTraceAux 2 false (if side = 2 then seed2 else seed6) 37).2.2) u rem pKn pLv ppLv).getD k (0, 0)).2 := by
  induction rem generalizing u pKn pLv ppLv k with
  | zero => omega
  | succ rem ih =>
    have hcur := stepGridFast_sound hm side c4 hside hc4 hneg6 u pKn pLv ppLv hPrev hPrev2
    dsimp only at hcur
    cases k with
    | zero =>
      rw [buildGridFastAux, Nat.add_zero]
      change LayerOk _ _ _ u _ _
      simpa only [List.getD, List.getElem?_cons_zero, Option.getD_some] using hcur
    | succ k =>
      rw [buildGridFastAux, show u + (k + 1) = (u + 1) + k by omega]
      have hnext := ih (u + 1) _ _ pLv
        (fun _ => by simpa only [Nat.add_sub_cancel] using hcur)
        (fun _ ia hia ib hib hbit => by
          have hp1 := hPrev (by omega)
          have hkn1 := hp1.1 _ hbit
          simpa only [show u + 1 - 2 = u - 1 by omega] using (hp1.2 ia hia ib hib hkn1).mpr hbit)
        k (by omega)
      simpa only [List.getD, List.getElem?_cons_succ] using hnext

lemma grid2_layer_ok {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u < 27) :
    LayerOk (2 * 2^m) (4 * (2 : ℤ)^m) (2 * (2 : ℤ)^m) u
      (grid2List.getD u (0, 0)).1 (grid2List.getD u (0, 0)).2 := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h := buildGridFastAux_sound hm 2 97 (Or.inl rfl) (by omega) (fun h => by omega)
    27 0 0 0 0 (fun h => by omega) (fun h => by omega) u hu
  rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, Nat.zero_add] at h
  exact h

lemma grid2_m6_layer_ok {m : ℕ} (hm : 6 ≤ m) (u : ℕ) (hu : u < 27) :
    LayerOk (2 * 2^m) (4 * (2 : ℤ)^m) (2 * (2 : ℤ)^m) u
      (grid2List6.getD u (0, 0)).1 (grid2List6.getD u (0, 0)).2 := by
  have hm5 : 5 ≤ m := by omega
  have hs64 : (64 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h := buildGridFastAux_sound hm5 2 225 (Or.inl rfl) (by omega) (fun h => by omega)
    27 0 0 0 0 (fun h => by omega) (fun h => by omega) u hu
  rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, Nat.zero_add] at h
  exact h

lemma grid6_layer_ok_of_neg_b {m : ℕ} (hm : 5 ≤ m)
    (hneg6 : ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    (u : ℕ) (hu : u < 21) :
    LayerOk (6 * 2^m) (10 * (2 : ℤ)^m) (8 * (2 : ℤ)^m) u
      (grid6List.getD u (0, 0)).1 (grid6List.getD u (0, 0)).2 := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hne : (6 : ℕ) ≠ 2 := by decide
  have h := buildGridFastAux_sound hm 6 97 (Or.inr rfl) (by omega) (fun _ => hneg6)
    21 0 0 0 0 (fun h => by omega) (fun h => by omega) u hu
  rw [if_neg hne, if_neg hne, if_neg hne, if_neg hne, Nat.zero_add] at h
  exact h

def gridIdx (a b : ℤ) : ℕ := (a + 46).toNat * 80 + (b + 15).toNat

theorem grid2_lookup_sound {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u < 27) (a b : ℤ)
    (ha1 : -46 ≤ a) (ha2 : a ≤ 29) (hb1 : -15 ≤ b) (hb2 : b ≤ 56)
    (hkn : (grid2List.getD u (0, 0)).1.testBit (gridIdx a b) = true) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u) ↔
      (grid2List.getD u (0, 0)).2.testBit (gridIdx a b) = true) := by
  have h := (grid2_layer_ok hm u hu).2 (a + 46).toNat (by omega) (b + 15).toNat (by omega) hkn
  have ha : (((a + 46).toNat : ℤ) - 46) = a := by omega
  have hb : (((b + 15).toNat : ℤ) - 15) = b := by omega
  rwa [ha, hb] at h

theorem grid2_m6_lookup_sound {m : ℕ} (hm : 6 ≤ m) (u : ℕ) (hu : u < 27) (a b : ℤ)
    (ha1 : -46 ≤ a) (ha2 : a ≤ 29) (hb1 : -15 ≤ b) (hb2 : b ≤ 56)
    (hkn : (grid2List6.getD u (0, 0)).1.testBit (gridIdx a b) = true) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u) ↔
      (grid2List6.getD u (0, 0)).2.testBit (gridIdx a b) = true) := by
  have h := (grid2_m6_layer_ok hm u hu).2 (a + 46).toNat (by omega) (b + 15).toNat (by omega) hkn
  have ha : (((a + 46).toNat : ℤ) - 46) = a := by omega
  have hb : (((b + 15).toNat : ℤ) - 15) = b := by omega
  rwa [ha, hb] at h

theorem grid6_lookup_sound_of_neg_b {m : ℕ} (hm : 5 ≤ m)
    (hneg6 : ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    (u : ℕ) (hu : u < 21) (a b : ℤ)
    (ha1 : -46 ≤ a) (ha2 : a ≤ 29) (hb1 : -15 ≤ b) (hb2 : b ≤ 56)
    (hkn : (grid6List.getD u (0, 0)).1.testBit (gridIdx a b) = true) :
    ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔
      (grid6List.getD u (0, 0)).2.testBit (gridIdx a b) = true) := by
  have h := (grid6_layer_ok_of_neg_b hm hneg6 u hu).2 (a + 46).toNat (by omega) (b + 15).toNat (by omega) hkn
  have ha : (((a + 46).toNat : ℤ) - 46) = a := by omega
  have hb : (((b + 15).toNat : ℤ) - 15) = b := by omega
  rwa [ha, hb] at h

end KnightSectorAnalytic


namespace KnightSectorData

open KnightBits KnightStrip KnightPacked KnightSectorAnalytic

def dLo (mv : ℕ) : ℤ := -54 + 5 * (mv : ℤ)

def tbl1Row : ℕ → ℕ → ℕ
  | 0, td => match td with
    | 0 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 1 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 2 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 3 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 4 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 5 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | 6 => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
    | _ => 330859254031639065344688857857538498130757868047328989840138174385344050412624844656924707660160578781424752449748102303496622689125672966371386502449316762843964894454166318093847391534227393611970802809394540589958475499370017376346499487729691315188229510731142337324105012877215557820784157641647452896695750682560445201969803846324665214856153577180250819625744538724728832
  | 1, td => match td with
    | 0 => 2646874032253112522757508802709313832800894085533568153415081535379258479508647065100990585706927420794626381071093410181714572627859568342747055535116083447563242330841000262597689654937436789802041203592741590814790409850941736031596806803050881677478802028591817673268510896323847111650003946590387956717227876087472641663694053542891069077335438492976249708811859029244510208
    | 1 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 2 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 3 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 4 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 5 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | 6 => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
    | _ => 2481444405237293024522123414841672310499015390222991497172113638309846521881526502204184007524837074602870783654419170189541714150217032791329359993916719873097350862510361866612255935080327861571456808840575597208121771423331923609881066456554403981969025487812824639971417787757249032569909562637614266110709189636703440430663755833971378050814430920458814455163800983082893312
  | 2, td => match td with
    | 0 => 20167798831927211178869209396674590017198540321642325402840529178503349133771883443614392435892736339639127082404739634368002729630900223085936212469040048033029648068266606971912218110393220008815223718579895878356937131953011318458450728386335919904330804462725222978986393153868607682532941356533931398593392956670004468068398759177373030042852318312799890152668852616568263680
    | 1 => 21481542557937935416355890193137932497959154780852395922357725606947042037605998401025088979444425696974596997818593130791694339234166411465199068502590208639538535291081797613859851381676793752862102979476643880013506534198544238698981213850696682457107071678251415729138904681798073696534019519473277287920986960224685113315924888738127263684069941514483293119114574239078040576
    | 2 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 3 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 4 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 5 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | 6 => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
    | _ => 21403674389487944020897440369986572085056978351051955440612271009038428355802336905748676768729647273451525795445863205727151030371439777119076949554433161125933562650999480167146794902744008426560842164376598329999365273104574847825887217844148905686518791753832369383243367909011878284696526227781822840391402485445430668724911203590350304087723380839595542811856942754464809984
  | 3, td => match td with
    | 0 => 158851820926282161086273943731320239405276303655501307314571053498778812732986174209762593404759725799588986443500449126200221991234829997517755145578865286848054297931734440879521778438734407708949138618338126004788886690524376752107358900488311862902605935703797118890370096274926617408166331427560727920421831335006674408698521787840943562009775988432263112941657932801014628352
    | 1 => 168776992716743674103882713299472905440106305277149856674355369602489514531665267487216520553167019721718431578797385116413195837300651545849018545685060869631340056524549479926443963512295301413620684796513442750966534439582956174290815806596451678074805919975653727419041641390219873224130188281237612969429949266209369145240086372851545934096537553628423947236286864090128711680
    | 2 => 169397514741670209357918223389101798886023578465825713571822205881463826140627197910370134687142158745222919120073726639894666195977624731156127903030377004443201704481112436343507667524481752333354349915894513367361031366796319928867117592423140191951104378024473438901066999679654020865614588485610370701334668374839163291812998005981586220477570618596147041544726188644861214720
    | 3 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | 4 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | 5 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | 6 => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
    | _ => 169358580657445248923634925123596260697274693685962141013723273667170046538119456065528593585707516102867053432348005881342864270849150748009509787252398105581233666036806023586859172466512230917491681006357235425576575696485546210235920194283129169643572099202607889247553997958512478089524552594390313291873485015674049360153257685961936381978506210318807482087249855331860217856
  | 4, td => match td with
    | 0 => 1290682177159284183609246054794398644642128192497900567956309866567537035627487309097821857337003413556098139071552614581276628214315629603821060124493374001222226275122054830963298601349189792052638133481408845996918857599384750575152179123087684778244936025055054223102188588713263286821566034421157766057922460635435800837991058287406804536967257215433311149720246977692633661440
    | 1 => 1370088398132655123374580929455988957861589665163144468139327835168445098105664201141447386232351638876415058599893231138265227840162025209083872141289495290242148168067128025036750166177726932358039545785685781121245244639553619568874547946877809441321231174870578657484143980905421241528931984871335867394443890921264676432743237317617728879769795593466582468862775036199178338304
    | 2 => 1375049848094222963709385722768811473084259880771470797160678816850113922887882458686021457944128116159797987132097782862766083585806767701180571655853139613411664100653643038853456428819857773613394898681348830643753517809805467143567914549033613798110353663481255592769255873347450843372542359888113336531889134897694323612216754478252648565979922722700071704420445418271633571840
    | 3 => 1375049772365393951440011298127603570169099609817001751105761091079013431997801402606186345585600664132289569501819988796383311643047864177413238099742620812567994322151151036448400337362011057118718092227970051007005529668297269462410111357229679340057127816015279351860327578120187955042674829740993962164329182524858348250930719793086447282094422346712677590193832107107608952832
    | 4 => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
    | 5 => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
    | 6 => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
    | _ => 1375051059755487160019376517028137919726824216042975534097641627999395528301050256065985401244516552615305069571017976032565737812114252821431336350542971392912694540957205146998185070609369793375637641300150708944790854450210099310422004032535447670993428005263552319296907522534848205868429614568095734267071396425879942503620373220785853720866837158499529438421334073532777234432
  | 5, td => match td with
    | 0 => 10166642552053534725760574870405870693254106000972758351522633377073283497635326428136666422828335791214810154371877643183907216035942021757358206265670276266756949656816318506641442898540821529331074253373761934009289197299975238339885211216481765402501319643796006778511437955615721616937044620283859695333588283180527169409445040493679704425519959252625049362922159706294005530624
    | 1 => 10801737832973852609745409114896247039988492886031923903077194580682945460706251695598663280462055179250103966085452120366193702301417587402429595245299789560795775165473278056586346655733319840273062956801171771642282509545939865543553402292184062459250453666280277688147996003335846887909027909106933409191285116346524689054723654306179171789086451211513433762716071631035922644992
    | 2 => 10841479110796715582671476190347464267716726033588841912546626226471590607863616556538224626125564485448825965348823894489181346687757151469786219859320914611742804435640511395726477297489394772206213567113228484724653875272614467191895216841523734619190979526305714425005317955697229051204110018409035464532353800358696366785702431806010145162135068838177670426858054194066029019136
    | 3 => 10841440943466893398906766171210753574504975473248816659014712953133550466016403084574105708307351880606113055795383427965422492512609914393642554681594648378983868223820939998492400598192027671353401277702880987734257987941763352377024157684270249737490929328068678947069934839823886791140523978646865402948798003569176974790678883670457236983461093636746028096141529330695968653312
    | 4 => 10841440337636261300751770774081090351183693305613064290547945641641605950108991859337765813939460041838452904982909487078111481062505670470957695335266579769455451296758761145268720801747885582961008472290454342794775732501630372095124655961195552735320567626117426069286875278700577744738104492364957874914702396040038107335556410918427785255380581267229114746395068595927714365440
    | 5 => 10841440337636261300751770774081090351183693305613064290547838115444536441342992096184821389120089964868283431105453346793942901527964048825071648800745052166225362314553050154590309216296093269728731864172385533775876542674193230968849041640756069801552423310938639957027331615884800279728199014182226636473628188053168663190434657872849268968543390233265184947499802767329601781760
    | 6 => 10841440337636261300751770774081090351183693305613064290547838115444536441342992096184821389120089964868283431105453346793942901527964048825071648800745052166225362314553050154590309216296093269728731864172385533775876542674193230968849041640756069801552423310938639957027331615884800279728199014182226636473628188053168663190434657872849268968543390233265184947499802767329601781760
    | _ => 10841440337636261300751770774081090351183693305613064290547838115444536441342992096184821389120089964868283431105453346793942901527964048825071648800745052166225362314553050154590309216296093269728731864172385533775876542674193230968849041640756069801552423310938639957027331615884800279728199014182226636473628188053168663190434657872849268968543390233265184947499802767329601781760
  | 6, td => match td with
    | 0 => 82584025579360339918124515451480940335868929167311720102425600441019471333314931352378999109582920647369806677237473894220625964924693285678624001168876024077033697064024885078075743651301370041459215376110632093634158902872337085770415601780138179972117441759180520025358710657428214772238589076872421978204894398714735664704573838552606642677204385864576317261400174083092026228736
    | 1 => 87666096723946814615790292679492252860106541110076815170072911473224194192800285692848310242577092231663920470406862695958894709289954128517917041458536739519942718473471107090106389524342275862682252943361271164626254139309072866398106562200417253682773688314608032203844458758488638959306562744974248675771039511765370812772061116789351363157650022111865170692881743902065979031552
    | 2 => 87982403320287789731507115665183809805708723746922991377876099888178493166291611073119324287902598111534351282465353779618652843327472781124566296752884272230471926429315505835465657832472853758738155969014663934186958486902856575908848979464417777948834186753143323488043236539103074635791427174036875784884263292965513464563559588669353726810239682845998658111055915500514259763200
    | 3 => 88002254572618994077010296495016778930620908418433646145130591196935007054620761992463009680332747826860625001754311968394474393764420121970541750540589759606502170999895710527219823075457503695936518753803373882514529998611062163658112382026750133837916032134202091950944557951993223492635817548788142188577860863958284791527712691753457315421431615091444292706359798234702359298048
    | 4 => 88002254572618994077010296495016778670638516573833600888992715488057360805175201730398059111455651162857174662246218536285162249566791777495028142427249557680994914105283761389956338225577530351313896955413653292285008706942871348388595084554996844304350143385143046350867536872207356801833847047192746337844180369479125550610020174819072993545584920331425296793677876170635018764288
    | 5 => 88002259419264050862250259672054084518381101407766689308760107908775199811698303391668218787011817269161632751707119985583891892654343240476211290353411788988097190778663456987900620884973383615370318727599244120816924145116823284546607572193207462051207605084138416523485131359374731976348955716262123313698716614161042638352284640571010691628692541297445960196673895451454307565568
    | 6 => 88002254572618994077010296495012769680983945348288681774037933621545197280485711594191505505880443369542409979665641912370111130603831551047905138251893845938385270195791877503802412912602028089753636770294825027726055138372095637132186703329710846446019445605202901057481381570245153594497576727990459592002792803762719775659508738142114105541909316196341259286469345475933455253504
    | _ => 88002254572618994077010296495012769680983945348288681774037933621545197280485711594191505505880443369542409979665641912370111130603831551047905138251893845938385270195791877503802412912602028089753636770294825027726055138372095637132186703329710846446019445605202901057481381570245153594497576727990459592002792803762719775659508738142114105541909316196341259286469345475933455253504
  | 7, td => match td with
    | 0 => 650505726871128182870556610416552807737795147714717396463118558149302654747963967294495746107459055580304534449511376492098638717689731235858808713087089327814250554685430952736811667056529766058098303293363888098911853197481334333468586083614087843624878415179264765592031298243982293699410010565634206383787357200210300318936877548229029565876862121376101476718919768073420247400448
    | 1 => 691162332374736770498177577580852092505086208998336981787063690672779492706031977450254080853273488115171144457105593564765232223538641190027112727264614607258809384825685181127593810907361958069511187294399852103355941051383549240357729917981408210686594322214842011231444322209717711794125368488928946047589867942808306313085340838557524041605058809288142954247519411074726579142656
    | 2 => 693702711075132490044572945296874824759422881041687971910119376487286412580905115787987914967971973692530495548858540958572727357704692318255862593213074129959695968361355158994521870334208013093102627748352319671249957103432760666868812766042386871105746470257918706217080989236374370137127782723266449476527741756210847991333910835403571034531231925439528883583380183435609211142144
    | 3 => 693862143887634945308857647856199831978909137742896003783208134972943855307027367130676140815275365804144053422862733499097017761930793790678405771139133006457673772773593219630397808170980967747129716593872162998819796272039648802935287118492313398512457633101532410685283290577811753636929616197689436647971518959644059799495892688228633263142968823372648271752023228566315332534272
    | 4 => 693861523517067676798142361195424691297916198083885578473134778051499327981241794528261249021739207197884802250111622015475297277818958859929643206978290933494353113993178856541331732188578236992899868588600860459186994158725720544604675248461721386040491190873850407295191128621500428541177051848731025913085884527618685049878582992874059716847000746059065630170684815629498200358912
    | 5 => 693861523517067676798142361195424691297916198083885578473135182856005942602478499540384859000078652730152831792526855169475109052184288153809093493706141703068146531437139280655878698018109591054190793947155374573102320290336909620592791066690336076132304307059233327129814830813730955114753599326245292575641752290201643158838204238529873735530245031162927098246621049509671969226752
    | 6 => 693861523517067676798142361195424691297916198083885578473135182856005942602478499540384859000078652730152831792526855169475109052184288153809093493706141703068146531437139280655878698018109591054190793947155374573102320290336909620592791066690336076132304307059233327129814830813730955114753599326245292575641752290201643158838204238529873735530245031162927098246621049509671969226752
    | _ => 693861523517067676798142361195424691297916198083885578473134778051499327981241794549691421165464553616853374414781825221008188162838567666643910802616018272295788073893049476294653975402394595025446295891357585396678246802619439718138804928137560116407997838775878440489042997961529102963790918929214772317331304094328090948837040536501541967233180065815975338045337192671780202872832
  | 8, td => match td with
    | 0 => 5286628304213669766267930501782288781970250075650016647346508188919680488416179274888032705048262362087995336402218655927170323490904261796204777970672343061142611967990097176679490808532552428746995540363179000837785462093276182181040260618322924693881143039242032033468862821994480222076616886639534041389645318274441583169545596727449559564491093320179207066939889465304775078707200
    | 1 => 5611881148185742712164143302319335134001435850651685227291782318434140437373624677787435489415063909888537866580975231324128939650988912666910286960674034563016818337195859337038291560670083362337052965411080192626947331585648387934524367852702412316203818385941231909259225403024038690865337147292650319234469685694746475679363231831388740600362245989873378303778121866167536087728128
    | 2 => 5632209145600017720600116475590693447207664640797075105669350736860546878296707764031618738610756891540841124897292436859083322231002632465459596520560502958764201668420004087927702486736728944278355198403535391861582510138837971064393046150164861016988977398811849969650057995157648971918557286179560284338448295325622661633397340377658471569108695371345594187708790115797096785248256
    | 3 => 5632209145600017720600116475590693384567201288121676835615973816459485857593748360145003229644213257430743914125581984173110368083922946115719021911539063925804983510863489294555923032688333741007649491679786021564409187617193139275769517901124192464048537789407249462979005142873309369404885960606177035271020030690237774591297512223612507583924356009884038775230573742881940984299520
    | 4 => 5632209145600017720600116475590693384567201288121676835616751041112185930368221942276403872103283554965838210996761024906154558841564676260293148072336223857329965606828753290214211219230063890991074200124257164204347254406578440221130897045193188495754078858909227035878721431603570906055181011020013704587706169249202096350655050328581948424588338369980845327422401009430031832711168
    | 5 => 5632209145600017720600116475590693384567201288121676835616815809833244269766094740787353925641539413093762736474635233340723336550116461380251631544095715612927637889990607469531705991986211742894799420289404217230046147869265528856820070656364248572919777949772117524728644184204543596741960526340195244994222422333377322962427701319586106788730347271066916735643579302600805724454912
    | 6 => 5632209140753446616621028537070921089954560056678287401590799936259297034050251906830825337010177485488414505749802183357508302932825137808129339209723611307752896457314987612846018775416835285900438439209905360364142724336425894368103657315676143680659240842655511549755857002241681511580751675329280567204457880567445941607752284394651204645306439958636126076100666651328674764161024
    | _ => 5632209140753446616621028537070921089954560056678287401590799936259297034050251906830825337010177485488414505749802183357508302932825137808129339209723611307752896457314987612846018775416835285900438439209905360364142724336425894368103657315676143680659240842655511549755857002241681511580751675329280567204457880567445941607752284394651204645306439958636126076100666651328674764161024
  | _, _ => 0

def tbl1Bit (td um : ℕ) (d : ℤ) (mv : ℕ) : Bool :=
  if decide (mv ≤ 8) && decide (d ≤ 3 * (mv : ℤ)) && decide (dLo mv ≤ d) then
    (tbl1Row mv td).testBit ((um % 16) * 80 + (d + 54).toNat)
  else false

lemma tbl1Row_ge7 (mv td : ℕ) (htd : 7 ≤ td) : tbl1Row mv td = tbl1Row mv 11 := by
  rcases mv with _ | _ | _ | _ | _ | _ | _ | _ | _ | mv <;>
    (rcases td with _ | _ | _ | _ | _ | _ | _ | td <;> try omega) <;> rfl

lemma tbl1Bit_ge7 (td um : ℕ) (d : ℤ) (mv : ℕ) (htd : 7 ≤ td) :
    tbl1Bit td um d mv = tbl1Bit 11 um d mv := by
  unfold tbl1Bit
  rw [tbl1Row_ge7 mv td htd]

lemma tbl1Bit_um_mod (td um : ℕ) (d : ℤ) (mv : ℕ) :
    tbl1Bit td (um % 16) d mv = tbl1Bit td um d mv := by
  unfold tbl1Bit
  rw [Nat.mod_mod]

def tbl1NbVal (td up mv : ℕ) (d dx dy : ℤ) : Bool :=
  let rem : ℤ := (td : ℤ) - (dy - dx)
  if decide (td < 11) && decide (rem = -1) then false
  else if decide (td < 11) && decide (rem < -1) then
    let tdq := min 11 (-2 - rem).toNat
    let dq := d + 1 + (td : ℤ) - dx - 2 * dy
    let mq : ℤ := (mv : ℤ) - 3 - (td : ℤ) - dx
    if 0 ≤ mq then tbl1Bit tdq up dq mq.toNat else false
  else
    let tdq := if td == 11 then 11 else min 11 rem.toNat
    let dq := d - (2 * dx + dy)
    let mq : ℤ := (mv : ℤ) - 2 - dy
    if 0 ≤ mq then tbl1Bit tdq up dq mq.toNat else false

def checkTbl1Point (td um mv : ℕ) (d : ℤ) : Bool :=
  let got := tbl1Bit td um d mv
  if mv == 0 then
    let exp := decide (d ≤ 0 ∧ (-d) % 4 = 0) && (((-d) / 4).toNat &&& (um % 16) == ((-d) / 4).toNat)
    got == exp
  else if decide (((mv : ℤ) - d) % 2 ≠ 0) then
    got == false
  else
    let up := (um + 15) % 16
    if decide ((((mv : ℤ) + d) / 2) % 2 ≠ 0) then
      got == (if 2 ≤ mv then tbl1Bit td up d (mv - 2) else false)
    else if decide (2 ≤ mv) && tbl1Bit td up d (mv - 2) then
      got == true
    else
      let cnt :=
        (tbl1NbVal td up mv d 1 2).toNat +
        (tbl1NbVal td up mv d 2 1).toNat +
        (tbl1NbVal td up mv d (-1) 2).toNat +
        (tbl1NbVal td up mv d (-2) 1).toNat +
        (tbl1NbVal td up mv d 1 (-2)).toNat +
        (tbl1NbVal td up mv d 2 (-1)).toNat +
        (tbl1NbVal td up mv d (-1) (-2)).toNat +
        (tbl1NbVal td up mv d (-2) (-1)).toNat
      got == (cnt == 1)

def checkTbl1All : Bool :=
  (List.range 12).all fun td =>
    (List.range 16).all fun um =>
      (List.range 9).all fun mv =>
        let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
        (List.range len).all fun off =>
          checkTbl1Point td um mv (dLo mv + (off : ℤ))

theorem checkTbl1All_ok : checkTbl1All = true := by decide +kernel

def checkTbl1Gen04 : Bool :=
  (List.range 5).all fun u =>
    let pk := KnightPacked.packed u
    (List.range 9).all fun mv =>
      if 2 * u < mv then true
      else
        let b : ℤ := 2 * (u : ℤ) - (mv : ℤ)
        let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
        (List.range len).all fun off =>
          let d := dLo mv + (off : ℤ)
          if (-b - d) % 2 != 0 then true
          else
            let a := (-b - d) / 2
            pk.testBit (KnightPacked.sqBit a b) == tbl1Bit 11 (u % 16) d mv

theorem checkTbl1Gen04_ok : checkTbl1Gen04 = true := by decide +kernel

def c1Pat : ℕ → ℕ → ℕ
  | 0, d => match d with
    | 0 => 10280
    | 1 => 17476
    | 2 => 4112
    | 3 => 17476
    | 4 => 10920
    | 5 => 4112
    | 6 => 11368
    | 7 => 21588
    | _ => 0
  | 1, d => match d with
    | 0 => 17476
    | 1 => 0
    | 2 => 10280
    | 3 => 17476
    | 4 => 4112
    | 5 => 17476
    | 6 => 10920
    | 7 => 4112
    | _ => 0
  | 2, d => match d with
    | 0 => 43690
    | 1 => 0
    | 2 => 17476
    | 3 => 0
    | 4 => 43690
    | 5 => 17476
    | 6 => 4112
    | 7 => 17476
    | _ => 0
  | 3, d => match d with
    | 0 => 0
    | 1 => 0
    | 2 => 43690
    | 3 => 0
    | 4 => 17476
    | 5 => 0
    | 6 => 43690
    | 7 => 17476
    | _ => 0
  | 4, d => match d with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 43690
    | 5 => 0
    | 6 => 17476
    | 7 => 0
    | _ => 0
  | 5, d => match d with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 43690
    | 7 => 0
    | _ => 0
  | 6, d => match d with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | _ => 0
  | _, _ => 0

def c1Bit (kp d : ℕ) (Y : ℤ) : Bool :=
  (c1Pat kp d).testBit ((Y % 16).toNat)

def checkC1MaskBand (msk : ℕ) : Bool :=
  (List.range 7).all fun kp =>
    let band := (KnightStrip.runFast 1 false (KnightStrip.spread msk 5) (21 + kp)).2
    let dt : ℤ := (kp : ℤ) - 3
    (List.range 8).all fun d =>
      let dy : ℤ := 2 * dt - (d : ℤ)
      (List.range 16).all fun off =>
        let rz : ℕ := 32 + off
        if (dy + (rz : ℤ) - dt) % 2 != 0 then true
        else if msk == 3 then
          if decide (0 ≤ dt ∧ (dy = -2 ∨ dy = -1) ∧ (rz : ℤ) ≤ 48 + dy - 3 * dt) then
            (KnightStrip.get band d).testBit (56 + rz) == c1Bit kp d (rz : ℤ)
          else true
        else
          (KnightStrip.get band d).testBit (56 + rz) == c1Bit kp d (rz : ℤ)

def checkC1Masks : Bool :=
  ([6, 19, 25, 12, 3] : List ℕ).all checkC1MaskBand &&
  -- Wrong-parity inheritance across kp in 1..6 (dt in -2..3):
  (List.range 6).all (fun k =>
    let kp := k + 1
    let dt : ℤ := (kp : ℤ) - 3
    (List.range 8).all fun d =>
      let dy : ℤ := 2 * dt - (d : ℤ)
      (List.range 16).all fun r =>
        if (dy + (r : ℤ) - dt) % 2 == 0 then true
        else if d ≤ 1 then c1Bit kp d (r : ℤ) == false
        else c1Bit kp d (r : ℤ) == c1Bit (kp - 1) (d - 2) (r : ℤ)) &&
  -- Target formula for u in 0..3, dy in {-2, -1}:
  (List.range 3).all (fun u =>
    let kp := u + 3
    (List.range 16).all fun r =>
      c1Bit kp (2 * u + 2) (r : ℤ) == decide ((r : ℤ) % 2 = 1) &&
      c1Bit kp (2 * u + 1) (r : ℤ) == false) &&
  (List.range 16).all (fun r => c1Bit 6 7 (r : ℤ) == false)

theorem checkC1Masks_ok : checkC1Masks = true := by decide +kernel

def cornerKn : ℕ → ℕ
  | 0 => 447482867162344559924676950451979128008929801461255069514770243342163558365223666244851545834944609903624761706578976222800562381506216688883438236205426025113793205652430178008829296500960922795927914584654490658395046524591961918120987064027578113
  | 1 => 447482847158301256627559850225875590001775902477906113300667665798706593128147974831766530006936355541845011230486345660173854365283573421649867811233172976864708560478442265382373629740806584755655222026704985579358146680606640838316643610439712769
  | 2 => 223768642388025049873278035281287151396746290330843190845615964711735413032473629768769998029415423850347488232386486882203516405599497855877158501164545131149553837188090529232261288986311714103643485901301524562553693831891004789099507562902978561
  | 3 => 223850258884702502109022992310312945616451677388374354988955476546643986218939480934383673667348462945288878277963919605215606583541880311525327410514243562926008052288091890343539386759311124269714669109591294798907348100074077865704659673239519233
  | 4 => 224176724871412311059091946014242494653777172615039339764758711071050055107901236513623250651570968813164282231934148794488271769907496048573146368630787162630701072577778339230650130956882634640095699072966929203863520377756464870970684781734395905
  | 5 => 225482588818251546863394983665071852376680304154599941573370079801234783571913976342092836631858081873236616758556435703091843415694265770921581872050944055619707793057413203633722308063254079290270936440895746354937980737520459357387615461844189185
  | _ => 0

def cornerLv : ℕ → ℕ
  | 0 => 986866136119004047705295432905104837074977146075565633719389762448385230300966395329752558575889352742350199444284555985444596653793840773151309933508303170452278039529854375081650396308680233059890959757449560606797312266537680322126275444736
  | 1 => 986866136910788274778295516087292433307878691146334630341449140548113108650017985001720078162757598078181697506013936454696802417293892402629744668615616116858187482354641271578727738107390705407013359163571493547105149615760218669818650296320
  | 2 => 960194079179268857681976108924407402119299657857070997699864109301056959698747456715634349359271380915209977863640203492913247210677414942308291244406292796673806852036585213344875424963743449308097499099027947139177767653590670134516545224704
  | 3 => 853505848203510610343075794348099933734183442931796114585789692756382698676831713085327373782738403180806411999729664263470832041614014539610803487042782323134966534309818421176798975411521415843557636403169964301788917450268979867489809727488
  | 4 => 794889263260854765135778935699654377675359870055068692850585932236174807930584052071179453965711383443770209486397065429886735809324293912344436077234786364131119931996358422038062572357869740057672807492932184794913730447159012098048
  | 5 => 2891790339501437606853069383834229291320027947391288766836720155159086269769708645444386733120491369465955948326886826737508943916617293054635565849083430733958457448659931574035661424532520625193806990625965709477994823680
  | _ => 0

def cornerKnown (k ix iy : ℕ) : Bool := (cornerKn k).testBit (ix * 32 + iy)
def cornerLive  (k ix iy : ℕ) : Bool := (cornerLv k).testBit (ix * 32 + iy)

def checkCornerCell (k ix iy : ℕ) : Bool :=
  let kn := cornerKnown k ix iy
  let lv := cornerLive k ix iy
  if !kn then true
  else
    let dt : ℤ := (k : ℤ) - 2
    let dx : ℤ := (ix : ℤ) - 11
    let dy : ℤ := (iy : ℤ) - 11
    if dx == dy then lv == false
    else if decide (k < 2 ∧ 2 * dt < dx ∧ 2 * dt < dy) then lv == false
    else if decide (2 * dt < dx ∧ 0 ≤ 2 * dt - dy ∧ 2 * dt - dy ≤ 7) then
      lv == c1Bit (k + 1) (2 * dt - dy).toNat dx
    else if decide (2 * dt < dy ∧ 0 ≤ 2 * dt - dx ∧ 2 * dt - dx ≤ 7) then
      lv == c1Bit (k + 1) (2 * dt - dx).toNat dy
    else if decide (1 ≤ k ∧ 2 ≤ ix ∧ ix < 24 ∧ 2 ≤ iy ∧ iy < 24) && cornerKnown (k - 1) ix iy then
      if cornerLive (k - 1) ix iy then lv == true
      else if decide ((dx + dy - dt) % 2 ≠ 0) then lv == false
      else if decide (2 ≤ k) &&
          (cornerLive (k - 2) (ix + 1) (iy + 2) || cornerLive (k - 2) (ix + 2) (iy + 1) ||
           cornerLive (k - 2) (ix - 1) (iy + 2) || cornerLive (k - 2) (ix - 2) (iy + 1) ||
           cornerLive (k - 2) (ix + 1) (iy - 2) || cornerLive (k - 2) (ix + 2) (iy - 1) ||
           cornerLive (k - 2) (ix - 1) (iy - 2) || cornerLive (k - 2) (ix - 2) (iy - 1)) then
        lv == false
      else
        let cnt :=
          (cornerLive (k - 1) (ix + 1) (iy + 2)).toNat +
          (cornerLive (k - 1) (ix + 2) (iy + 1)).toNat +
          (cornerLive (k - 1) (ix - 1) (iy + 2)).toNat +
          (cornerLive (k - 1) (ix - 2) (iy + 1)).toNat +
          (cornerLive (k - 1) (ix + 1) (iy - 2)).toNat +
          (cornerLive (k - 1) (ix + 2) (iy - 1)).toNat +
          (cornerLive (k - 1) (ix - 1) (iy - 2)).toNat +
          (cornerLive (k - 1) (ix - 2) (iy - 1)).toNat
        if 2 ≤ cnt then lv == false
        else
          (cornerKnown (k - 1) (ix + 1) (iy + 2) && cornerKnown (k - 1) (ix + 2) (iy + 1) &&
           cornerKnown (k - 1) (ix - 1) (iy + 2) && cornerKnown (k - 1) (ix - 2) (iy + 1) &&
           cornerKnown (k - 1) (ix + 1) (iy - 2) && cornerKnown (k - 1) (ix + 2) (iy - 1) &&
           cornerKnown (k - 1) (ix - 1) (iy - 2) && cornerKnown (k - 1) (ix - 2) (iy - 1)) &&
          (lv == (cnt == 1))
    else false

def checkCornerAll : Bool :=
  (List.range 6).all (fun k =>
    (List.range 26).all fun ix =>
      (List.range 26).all fun iy =>
        if cornerLive k ix iy && !cornerKnown k ix iy then false
        else checkCornerCell k ix iy) &&
  (List.range 4).all (fun u =>
    (List.range 8).all fun off =>
      let x0 : ℤ := (off : ℤ) - 1
      let ok2 := if -2 < x0 then
        cornerKnown (u + 2) (x0 + 11).toNat 9 &&
        (cornerLive (u + 2) (x0 + 11).toNat 9 == decide (x0 % 2 ≠ 0))
      else true
      let ok1 := if -1 < x0 then
        cornerKnown (u + 2) (x0 + 11).toNat 10 &&
        (cornerLive (u + 2) (x0 + 11).toNat 10 == false)
      else true
      ok2 && ok1)

theorem checkCornerAll_ok : checkCornerAll = true := by decide +kernel

def isExtraCorner (td : ℕ) (d : ℤ) : Bool :=
  (td == 1 && (d == -6 || d == 12)) ||
  (td == 2 && (d == -2 || d == 7)) ||
  (td == 3 && (d == -7 || d == -1 || d == 11)) ||
  (td == 4 && d == -3) ||
  (td == 5 && d == -5) ||
  (td == 6 && d == -1) ||
  (td == 7 && d == -6)

def inDomMod (td : ℕ) (xm : ℤ) (d : ℤ) : Bool :=
  let xm16 := xm % 16
  isExtraCorner td d ||
  decide (0 ≤ d ∧ d ≤ 5) ||
  (decide (d = 6) && decide (1 ≤ td)) ||
  (decide (d = 7 ∨ d = -1 ∨ d = -3) && decide (xm16 % 4 = 3)) ||
  (decide (d = -2 ∨ d = -4) && decide (xm16 % 2 = 0))

def predDomMod (td : ℕ) (xm delta d : ℤ) : Bool :=
  let xm16 := xm % 16
  if isExtraCorner td d || decide (d < 0 ∨ 7 ≤ d) then false
  else if d == 0 then decide (0 ≤ delta)
  else if decide (td = 0) && decide (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 6) then false
  else if d == 1 then decide (xm16 % 4 = 2 ∧ 1 ≤ delta)
  else if d == 2 then decide (xm16 % 4 = 3 ∧ 0 ≤ delta)
  else if decide (d = 3 ∨ d = 5) then decide (xm16 % 2 = 0 ∧ -1 ≤ delta)
  else if d == 4 then decide (xm16 % 2 = 1 ∧ 0 ≤ delta)
  else if d == 6 then decide ((xm16 % 8 = 7 ∧ 0 ≤ delta) ∨ ((xm16 % 4 = 0 ∨ xm16 % 4 = 1) ∧ -2 ≤ delta))
  else false

lemma isExtraCorner_ge8 (td : ℕ) (d : ℤ) (htd : 8 ≤ td) : isExtraCorner td d = false := by
  unfold isExtraCorner
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  omega

lemma inDomMod_ge8 (td : ℕ) (xm d : ℤ) (htd : 8 ≤ td) :
    inDomMod td xm d = inDomMod 11 xm d := by
  unfold inDomMod
  rw [isExtraCorner_ge8 td d htd, isExtraCorner_ge8 11 d (by decide),
      decide_eq_true (by omega : 1 ≤ td), decide_eq_true (by decide : 1 ≤ 11)]

lemma predDomMod_ge8 (td : ℕ) (xm delta d : ℤ) (htd : 8 ≤ td) :
    predDomMod td xm delta d = predDomMod 11 xm delta d := by
  unfold predDomMod
  rw [isExtraCorner_ge8 td d htd, isExtraCorner_ge8 11 d (by decide),
      decide_eq_false (by omega : ¬(td = 0)), decide_eq_false (by decide : ¬(11 = 0))]

lemma predDomMod_ge1 (td : ℕ) (xm delta d : ℤ) (h : 1 ≤ delta) :
    predDomMod td xm delta d = predDomMod td xm 1 d := by
  unfold predDomMod
  split_ifs <;> (try rfl) <;> (apply decide_eq_decide.mpr; omega)

def domNbState (td : ℕ) (xm d dt dx dy : ℤ) : Bool × Bool :=
  let rem : ℤ := (td : ℤ) - (dy - dx)
  if decide (td < 11) && decide (rem = -1) then (true, false)
  else
    let tdq : ℕ :=
      if decide (td < 11) && decide (rem < -1) then min 11 (-2 - rem).toNat
      else if td == 11 then 11 else min 11 rem.toNat
    let dX : ℤ := if decide (td < 11) && decide (rem < -1) then 1 + (td : ℤ) - dy else -dx
    let dq : ℤ := if decide (td < 11) && decide (rem < -1) then d + 1 + (td : ℤ) - dx - 2 * dy else d - (2 * dx + dy)
    let xmq := (xm + dX) % 16
    let dlq := dt - dX
    let mvq := 2 * dlq + dq
    if mvq < 0 then (true, false)
    else if decide (dt < 22 ∧ 0 ≤ mvq ∧ mvq ≤ 8 ∧ dLo mvq.toNat ≤ dq ∧ dq ≤ 24) then
      (true, tbl1Bit tdq ((xmq + dlq) % 16).toNat dq mvq.toNat)
    else if inDomMod tdq xmq dq then
      if 22 ≤ dt then
        if decide (1 ≤ dlq ∧ 8 < mvq) then (true, predDomMod tdq xmq 1 dq)
        else (false, false)
      else (true, predDomMod tdq xmq dlq dq)
    else (false, false)

def checkDomPoint (td : ℕ) (xm d : ℤ) : Bool :=
  if !inDomMod td xm d then true
  else if decide (td < 11) && decide ((3 * xm - d + 1 + (td : ℤ)) % 16 ≠ 0 ∨ (1 + (td : ℤ) - d) % 3 = 0) then true
  else
    let okUpper := (List.range 16).all fun off =>
      let dl : ℤ := (off : ℤ) - 12
      if 2 * dl + d < 0 then predDomMod td xm dl d == false else true
    let okTbl1 := (List.range 9).all fun mv =>
      if ((mv : ℤ) - d) % 2 != 0 then true
      else
        let dl := ((mv : ℤ) - d) / 2
        predDomMod td xm dl d == tbl1Bit td ((xm + dl) % 16).toNat d mv
    let okSteps := (List.range 26).all fun off =>
      let du : ℤ := (off : ℤ) - 2
      if 2 * du + d ≤ 8 then true
      else
        let dv := du - 1
        let wu := predDomMod td xm du d
        let wv := predDomMod td xm dv d
        if wv then wu == true
        else if decide (du < 23 ∧ (-d - du) % 2 ≠ 0) then wu == false
        else
          let lkLim : ℤ := min dv 22
          let lkLen := (lkLim + 6).toNat
          let locked := (List.range lkLen).any fun loff =>
            let dlk : ℤ := (loff : ℤ) - 6
            (domNbState td xm d dlk 1 2).2 || (domNbState td xm d dlk 2 1).2 ||
            (domNbState td xm d dlk (-1) 2).2 || (domNbState td xm d dlk (-2) 1).2 ||
            (domNbState td xm d dlk 1 (-2)).2 || (domNbState td xm d dlk 2 (-1)).2 ||
            (domNbState td xm d dlk (-1) (-2)).2 || (domNbState td xm d dlk (-2) (-1)).2
          if locked then wu == false
          else
            let s0 := domNbState td xm d dv 1 2
            let s1 := domNbState td xm d dv 2 1
            let s2 := domNbState td xm d dv (-1) 2
            let s3 := domNbState td xm d dv (-2) 1
            let s4 := domNbState td xm d dv 1 (-2)
            let s5 := domNbState td xm d dv 2 (-1)
            let s6 := domNbState td xm d dv (-1) (-2)
            let s7 := domNbState td xm d dv (-2) (-1)
            let lc := (s0.1 && s0.2).toNat + (s1.1 && s1.2).toNat + (s2.1 && s2.2).toNat + (s3.1 && s3.2).toNat +
                      (s4.1 && s4.2).toNat + (s5.1 && s5.2).toNat + (s6.1 && s6.2).toNat + (s7.1 && s7.2).toNat
            if 2 ≤ lc then wu == false
            else
              s0.1 && s1.1 && s2.1 && s3.1 && s4.1 && s5.1 && s6.1 && s7.1 && (wu == (lc == 1))
    okUpper && okTbl1 && okSteps

def checkDomAll : Bool :=
  (List.range 12).all fun td =>
    (List.range 16).all fun xm =>
      (List.range 21).all fun doff =>
        checkDomPoint td (xm : ℤ) ((doff : ℤ) - 8)

theorem checkDomAll_ok : checkDomAll = true := by decide +kernel

-- Combined single-evaluation packed-Nat grid checks across g2, g26, and g6:
lemma buildGridFastAux_length (side c4 : ℕ) (tr : List KnightStrip.Band) (u rem pKn pLv ppLv : ℕ) :
    (buildGridFastAux side c4 tr u rem pKn pLv ppLv).length = rem := by
  induction rem generalizing u pKn pLv ppLv with
  | zero => rfl
  | succ rem ih => simp [buildGridFastAux, ih]

lemma grid2List_length : grid2List.length = 27 := buildGridFastAux_length _ _ _ _ _ _ _ _
lemma grid2List6_length : grid2List6.length = 27 := buildGridFastAux_length _ _ _ _ _ _ _ _
lemma grid6List_length : grid6List.length = 21 := buildGridFastAux_length _ _ _ _ _ _ _ _

def mask6144 : ℕ := onesMask 6144

def packGridNat : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest =>
    ((p.1 &&& mask6144) ||| ((p.2 &&& mask6144) <<< 6144)) ||| (packGridNat rest <<< 12288)

lemma packGridNat_fst (g : List (ℕ × ℕ)) (u j : ℕ) (hj : j < 6144) :
    (packGridNat g).testBit (u * 12288 + j) = (g.getD u (0, 0)).1.testBit j := by
  induction g generalizing u with
  | nil => simp [packGridNat]
  | cons p rest ih =>
    rw [packGridNat]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, mask6144, onesMask_testBit,
          decide_eq_true hj, Bool.and_true,
          Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬(6144 ≤ j)), Bool.false_and,
          Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬(12288 ≤ j)), Bool.false_and,
          Bool.or_false, Bool.or_false]
    | succ u =>
      simp only [List.getD, List.getElem?_cons_succ]
      have hge1 : ¬((u + 1) * 12288 + j < 6144) := by omega
      have hge2 : 6144 ≤ (u + 1) * 12288 + j := by omega
      have hge3 : ¬((u + 1) * 12288 + j - 6144 < 6144) := by omega
      have hge4 : 12288 ≤ (u + 1) * 12288 + j := by omega
      rw [Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_and, mask6144, onesMask_testBit, decide_eq_false hge1, Bool.and_false,
          Nat.testBit_shiftLeft, decide_eq_true hge2, Bool.true_and,
          Nat.testBit_and, onesMask_testBit, decide_eq_false hge3, Bool.and_false,
          Nat.testBit_shiftLeft, decide_eq_true hge4, Bool.true_and,
          Bool.false_or, Bool.false_or,
          show (u + 1) * 12288 + j - 12288 = u * 12288 + j by omega]
      exact ih u

lemma packGridNat_snd (g : List (ℕ × ℕ)) (u j : ℕ) (hj : j < 6144) :
    (packGridNat g).testBit (u * 12288 + 6144 + j) = (g.getD u (0, 0)).2.testBit j := by
  induction g generalizing u with
  | nil => simp [packGridNat]
  | cons p rest ih =>
    rw [packGridNat]
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_and, mask6144, onesMask_testBit, decide_eq_false (by omega : ¬(6144 + j < 6144)), Bool.and_false,
          Nat.testBit_shiftLeft, decide_eq_true (by omega : 6144 ≤ 6144 + j), Bool.true_and,
          show 6144 + j - 6144 = j by omega,
          Nat.testBit_and, onesMask_testBit, decide_eq_true hj, Bool.and_true,
          Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬(12288 ≤ 6144 + j)), Bool.false_and,
          Bool.false_or, Bool.or_false]
    | succ u =>
      simp only [List.getD, List.getElem?_cons_succ]
      have hge1 : ¬((u + 1) * 12288 + 6144 + j < 6144) := by omega
      have hge2 : 6144 ≤ (u + 1) * 12288 + 6144 + j := by omega
      have hge3 : ¬((u + 1) * 12288 + 6144 + j - 6144 < 6144) := by omega
      have hge4 : 12288 ≤ (u + 1) * 12288 + 6144 + j := by omega
      rw [Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_and, mask6144, onesMask_testBit, decide_eq_false hge1, Bool.and_false,
          Nat.testBit_shiftLeft, decide_eq_true hge2, Bool.true_and,
          Nat.testBit_and, onesMask_testBit, decide_eq_false hge3, Bool.and_false,
          Nat.testBit_shiftLeft, decide_eq_true hge4, Bool.true_and,
          Bool.false_or, Bool.false_or,
          show (u + 1) * 12288 + 6144 + j - 12288 = u * 12288 + 6144 + j by omega]
      exact ih u

def gnKnown (len gn u : ℕ) (a b : ℤ) : Bool :=
  decide (u < len ∧ -46 ≤ a ∧ a ≤ 29 ∧ -15 ≤ b ∧ b ≤ 56) &&
  gn.testBit (u * 12288 + gridIdx a b)

def gnLive (len gn u : ℕ) (a b : ℤ) : Bool :=
  gnKnown len gn u a b && gn.testBit (u * 12288 + 6144 + gridIdx a b)

def gnLockedAt (len gn tau : ℕ) (a b : ℤ) : Bool :=
  decide (1 ≤ tau) &&
  (gnLive len gn tau a b ||
   gnLive len gn (tau - 1) (a + 1) (b + 2) || gnLive len gn (tau - 1) (a + 2) (b + 1) ||
   gnLive len gn (tau - 1) (a - 1) (b + 2) || gnLive len gn (tau - 1) (a - 2) (b + 1) ||
   gnLive len gn (tau - 1) (a + 1) (b - 2) || gnLive len gn (tau - 1) (a + 2) (b - 1) ||
   gnLive len gn (tau - 1) (a - 1) (b - 2) || gnLive len gn (tau - 1) (a - 2) (b - 1))

def gnSettledEq (l2 gn2 l6 gn6 : ℕ) (a b : ℤ) : Bool :=
  (List.range 20).any fun k =>
    let tau := k + 1
    (List.range (tau + 1)).all (fun i =>
      gnKnown l2 gn2 i a b && gnKnown l6 gn6 i a b && (gnLive l2 gn2 i a b == gnLive l6 gn6 i a b)) &&
    gnLockedAt l2 gn2 tau a b && gnLockedAt l6 gn6 tau a b

def gKnown (g : List (ℕ × ℕ)) (u : ℕ) (a b : ℤ) : Bool :=
  gnKnown g.length (packGridNat g) u a b

def gLive (g : List (ℕ × ℕ)) (u : ℕ) (a b : ℤ) : Bool :=
  gnLive g.length (packGridNat g) u a b

def gLockedAt (g : List (ℕ × ℕ)) (tau : ℕ) (a b : ℤ) : Bool :=
  gnLockedAt g.length (packGridNat g) tau a b

def gSettledEq (g2 g6 : List (ℕ × ℕ)) (a b : ℤ) : Bool :=
  gnSettledEq g2.length (packGridNat g2) g6.length (packGridNat g6) a b

lemma gKnown_iff (g : List (ℕ × ℕ)) (u : ℕ) (a b : ℤ) :
    gKnown g u a b =
      (decide (u < g.length ∧ -46 ≤ a ∧ a ≤ 29 ∧ -15 ≤ b ∧ b ≤ 56) &&
       (g.getD u (0, 0)).1.testBit (gridIdx a b)) := by
  unfold gKnown gnKnown
  by_cases h : u < g.length ∧ -46 ≤ a ∧ a ≤ 29 ∧ -15 ≤ b ∧ b ≤ 56
  · rw [decide_eq_true h, Bool.true_and, Bool.true_and]
    exact packGridNat_fst g u (gridIdx a b) (by unfold gridIdx; omega)
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

lemma gLive_iff (g : List (ℕ × ℕ)) (u : ℕ) (a b : ℤ) :
    gLive g u a b = (gKnown g u a b && (g.getD u (0, 0)).2.testBit (gridIdx a b)) := by
  unfold gLive gnLive gKnown
  by_cases hk : gnKnown g.length (packGridNat g) u a b = true
  · rw [hk, Bool.true_and, Bool.true_and]
    unfold gnKnown at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact packGridNat_snd g u (gridIdx a b) (by unfold gridIdx; omega)
  · simp only [Bool.not_eq_true] at hk
    rw [hk, Bool.false_and, Bool.false_and]

def checkMiss2_m5N (l2 gn2 : ℕ) : Bool :=
  (List.range 8).all fun mv0 =>
    let mv := mv0 + 1
    let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
    (List.range len).all fun off =>
      let d := dLo mv + (off : ℤ)
      if ((mv : ℤ) - d) % 2 != 0 then true
      else
        (List.range 60).all fun b =>
          if (b + mv) % 2 != 0 then true
          else
            let u := (b + mv) / 2
            let a := (-(b : ℤ) - d) / 2
            if decide ((8 ≤ a + (b : ℤ) ∧ (a + (b : ℤ) ≤ 10 ∨ b ≤ 1)) ∧ (b : ℤ) - a < 64) then
              let td := min 11 (63 - ((b : ℤ) - a)).toNat
              gnKnown l2 gn2 u a (b : ℤ) && (gnLive l2 gn2 u a (b : ℤ) == tbl1Bit td (u % 16) d mv)
            else true

def checkMiss2_m6N (l26 gn26 : ℕ) : Bool :=
  (List.range 8).all fun mv0 =>
    let mv := mv0 + 1
    let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
    (List.range len).all fun off =>
      let d := dLo mv + (off : ℤ)
      if ((mv : ℤ) - d) % 2 != 0 then true
      else
        (List.range 60).all fun b =>
          if (b + mv) % 2 != 0 then true
          else
            let u := (b + mv) / 2
            let a := (-(b : ℤ) - d) / 2
            if decide (8 ≤ a + (b : ℤ) ∧ (a + (b : ℤ) ≤ 10 ∨ b ≤ 1)) then
              gnKnown l26 gn26 u a (b : ℤ) && (gnLive l26 gn26 u a (b : ℤ) == tbl1Bit 11 (u % 16) d mv)
            else true

def checkMiss6N (l6 gn6 : ℕ) : Bool :=
  (List.range 8).all fun mv0 =>
    let mv := mv0 + 1
    let len := (3 * (mv : ℤ) + 1 - dLo mv).toNat
    (List.range len).all fun off =>
      let d := dLo mv + (off : ℤ)
      if ((mv : ℤ) - d) % 2 != 0 then true
      else
        (List.range 2).all fun b =>
          if (b + mv) % 2 != 0 then true
          else
            let u := (b + mv) / 2
            let a := (-(b : ℤ) - d) / 2
            gnKnown l6 gn6 u a (b : ℤ) && (gnLive l6 gn6 u a (b : ℤ) == tbl1Bit 11 (u % 16) d mv)

def checkDomBase1415N (l2 gn2 l6 gn6 : ℕ) : Bool :=
  ([14, 15] : List ℕ).all fun Xn =>
    let X : ℤ := (Xn : ℤ)
    let a : ℤ := -X
    (List.range 12).all fun doff =>
      let d : ℤ := (doff : ℤ) - 4
      if !inDomMod 11 X d then true
      else
        let b : ℤ := 2 * X - d
        (List.range 20).any fun k =>
          let tau := k + 1
          (List.range (tau + 1)).all (fun i =>
            let exp := predDomMod 11 X ((i : ℤ) - X) d
            gnKnown l2 gn2 i a b && (gnLive l2 gn2 i a b == exp) &&
            gnKnown l6 gn6 i a b && (gnLive l6 gn6 i a b == exp)) &&
          gnLockedAt l2 gn2 tau a b && gnLockedAt l6 gn6 tau a b &&
          (predDomMod 11 X ((tau : ℤ) - X) d == predDomMod 11 X 1 d)

def inVGenBool (a b : ℤ) : Bool :=
  decide (0 ≤ b ∧ 0 ≤ 2 * a + b ∧ 2 * a - b ≤ 12 ∧ (13 ≤ b ∨ 0 < a ∨ 2 * a + b = 0))

def checkSectorEdgeOneN (l2 gn2 l6 gn6 : ℕ) (a b dx dy : ℤ) : Bool :=
  let aq := a + dx
  let bq := b + dy
  if inVGenBool aq bq then true
  else if decide (12 < 2 * aq - bq ∧ 6 ≤ bq) then true
  else if decide (14 ≤ -aq ∧ 0 ≤ bq ∧ inDomMod 11 (-aq) (-2 * aq - bq) = true) then true
  else gnSettledEq l2 gn2 l6 gn6 a b || gnSettledEq l2 gn2 l6 gn6 aq bq

def checkSectorEdgesN (l2 gn2 l6 gn6 : ℕ) : Bool :=
  (List.range 32).all fun aoff =>
    let a : ℤ := (aoff : ℤ) - 17
    (List.range 39).all fun boff =>
      let b : ℤ := (boff : ℤ)
      if !inVGenBool a b then true
      else
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b 1 2 &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b 2 1 &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b (-1) 2 &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b (-2) 1 &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b 1 (-2) &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b 2 (-1) &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b (-1) (-2) &&
        checkSectorEdgeOneN l2 gn2 l6 gn6 a b (-2) (-1)

def checkMiss2_m5 (g2 : List (ℕ × ℕ)) : Bool := checkMiss2_m5N g2.length (packGridNat g2)
def checkMiss2_m6 (g26 : List (ℕ × ℕ)) : Bool := checkMiss2_m6N g26.length (packGridNat g26)
def checkMiss6 (g6 : List (ℕ × ℕ)) : Bool := checkMiss6N g6.length (packGridNat g6)
def checkDomBase1415 (g2 g6 : List (ℕ × ℕ)) : Bool :=
  checkDomBase1415N g2.length (packGridNat g2) g6.length (packGridNat g6)
def checkSectorEdges (g2 g6 : List (ℕ × ℕ)) : Bool :=
  checkSectorEdgesN g2.length (packGridNat g2) g6.length (packGridNat g6)

def withNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

lemma withNat_eq (n : ℕ) (f : ℕ → Bool) : withNat n f = f n := by
  cases n <;> rfl

def checkAllGrids1BC : Bool :=
  withNat (packGridNat grid2List) fun gn2 =>
  withNat (packGridNat grid2List6) fun gn26 =>
  withNat (packGridNat grid6List) fun gn6 =>
    checkMiss2_m5N 27 gn2 &&
    checkMiss2_m6N 27 gn26 &&
    checkMiss6N 21 gn6 &&
    checkDomBase1415N 27 gn2 21 gn6 &&
    checkSectorEdgesN 27 gn2 21 gn6

theorem checkAllGrids1BC_ok : checkAllGrids1BC = true := by decide +kernel

lemma checkAllGrids1BC_parts :
    checkMiss2_m5 grid2List = true ∧
    checkMiss2_m6 grid2List6 = true ∧
    checkMiss6 grid6List = true ∧
    checkDomBase1415 grid2List grid6List = true ∧
    checkSectorEdges grid2List grid6List = true := by
  have h := checkAllGrids1BC_ok
  unfold checkAllGrids1BC at h
  rw [withNat_eq, withNat_eq, withNat_eq] at h
  unfold checkMiss2_m5 checkMiss2_m6 checkMiss6 checkDomBase1415 checkSectorEdges
  rw [grid2List_length, grid2List6_length, grid6List_length]
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma checkMiss2_m5_ok : checkMiss2_m5 grid2List = true := checkAllGrids1BC_parts.1
lemma checkMiss2_m6_ok : checkMiss2_m6 grid2List6 = true := checkAllGrids1BC_parts.2.1
lemma checkMiss6_ok : checkMiss6 grid6List = true := checkAllGrids1BC_parts.2.2.1
lemma checkDomBase1415_ok : checkDomBase1415 grid2List grid6List = true := checkAllGrids1BC_parts.2.2.2.1
lemma checkSectorEdges_ok : checkSectorEdges grid2List grid6List = true := checkAllGrids1BC_parts.2.2.2.2

end KnightSectorData


namespace KnightSectorProofs

open Finset KnightBits KnightPascal KnightStrip KnightCopy KnightGate KnightSettle
open KnightPacked KnightDiamond KnightSectorAnalytic KnightSectorData
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-! ## Section 1: List/Bool Extractors, CA Step Helpers, and Grid Wrappers -/

lemma all_range_of {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true)
    {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

lemma any_range_of {n : ℕ} {f : ℕ → Bool} (h : (List.range n).any f = true) :
    ∃ i < n, f i = true := by
  obtain ⟨i, hi, hf⟩ := List.any_eq_true.mp h
  exact ⟨i, List.mem_range.mp hi, hf⟩

lemma gen_diff_le_3u (u : ℕ) (a b : ℤ) (h : (a, b) ∈ gen u) :
    b - a ≤ 3 * (u : ℤ) := by
  induction u generalizing a b with
  | zero =>
    simp only [gen, Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  | succ u ih =>
    rw [mem_gen_succ] at h
    rcases h with hold | ⟨⟨q, hqg, hqn⟩, _⟩
    · have := ih a b hold; push_cast; omega
    · have hq := ih q.1 q.2 hqg
      have hstep := (mem_nbrs' (a, b) q).mp hqn
      dsimp only at hstep
      clear hqg hqn
      push_cast
      rcases hstep with hs | hs | hs | hs | hs | hs | hs | hs <;> omega

lemma mem_succ_iff_of_wrong_par {t : ℕ} {x y : ℤ}
    (hpar : (x + y) % 2 ≠ ((t + 1 : ℕ) : ℤ) % 2) :
    (x, y) ∈ gen (t + 1) ↔ (x, y) ∈ gen t := by
  refine ⟨fun hmem => ?_, fun hold => KnightBits.gen_le (Nat.le_succ _) hold⟩
  by_contra hold
  have hborn : KnightBits.Born (t + 1) (x, y) :=
    (KnightBits.born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨hmem, hold⟩)
  have hp := KnightBits.born_parity hborn
  dsimp only at hp
  exact hpar hp

lemma step_dead_of_prev_nb {t : ℕ} (ht : 1 ≤ t) {x y : ℤ} (hold : (x, y) ∉ gen t)
    {qx qy : ℤ} (hnbr : (qx, qy) ∈ nbrs (x, y)) (hprev : (qx, qy) ∈ gen (t - 1)) :
    (x, y) ∉ gen (t + 1) := by
  have hlock : KnightSettle.Locked t (x, y) := Or.inr ⟨(qx, qy), hnbr, hprev⟩
  rw [KnightSettle.stable (by omega : 0 < t) (Nat.le_succ _) hlock]
  exact hold

lemma bool_le_alive {t : ℕ} {p : ℤ × ℤ} {b : Bool} (h : b = true → p ∈ gen t) :
    b.toNat ≤ (KnightPacked.alive t p).toNat := by
  cases b with
  | false => simp
  | true =>
    have hm := h rfl
    simp [KnightPacked.alive, hm]

lemma step_dead_of_nb_ge2 {t : ℕ} {x y : ℤ} (hold : (x, y) ∉ gen t)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h0 : b0 = true → (x + 1, y + 2) ∈ gen t)
    (h1 : b1 = true → (x + 2, y + 1) ∈ gen t)
    (h2 : b2 = true → (x - 1, y + 2) ∈ gen t)
    (h3 : b3 = true → (x - 2, y + 1) ∈ gen t)
    (h4 : b4 = true → (x + 1, y - 2) ∈ gen t)
    (h5 : b5 = true → (x + 2, y - 1) ∈ gen t)
    (h6 : b6 = true → (x - 1, y - 2) ∈ gen t)
    (h7 : b7 = true → (x - 2, y - 1) ∈ gen t)
    (hcnt : 2 ≤ b0.toNat + b1.toNat + b2.toNat + b3.toNat +
                b4.toNat + b5.toNat + b6.toNat + b7.toNat) :
    (x, y) ∉ gen (t + 1) := by
  have l0 := bool_le_alive h0
  have l1 := bool_le_alive h1
  have l2 := bool_le_alive h2
  have l3 := bool_le_alive h3
  have l4 := bool_le_alive h4
  have l5 := bool_le_alive h5
  have l6 := bool_le_alive h6
  have l7 := bool_le_alive h7
  have hcard : 2 ≤ ((nbrs (x, y)).filter (· ∈ gen t)).card := by
    rw [KnightPacked.nbCount]
    omega
  rw [KnightBits.birth_iff]
  rintro (h | h)
  · exact hold h
  · omega

lemma step_iff_of_nb_eq {t : ℕ} {x y : ℤ} (hold : (x, y) ∉ gen t)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h0 : (x + 1, y + 2) ∈ gen t ↔ b0 = true)
    (h1 : (x + 2, y + 1) ∈ gen t ↔ b1 = true)
    (h2 : (x - 1, y + 2) ∈ gen t ↔ b2 = true)
    (h3 : (x - 2, y + 1) ∈ gen t ↔ b3 = true)
    (h4 : (x + 1, y - 2) ∈ gen t ↔ b4 = true)
    (h5 : (x + 2, y - 1) ∈ gen t ↔ b5 = true)
    (h6 : (x - 1, y - 2) ∈ gen t ↔ b6 = true)
    (h7 : (x - 2, y - 1) ∈ gen t ↔ b7 = true) :
    ((x, y) ∈ gen (t + 1)) ↔
      (b0.toNat + b1.toNat + b2.toNat + b3.toNat +
       b4.toNat + b5.toNat + b6.toNat + b7.toNat == 1) = true := by
  have e0 : KnightPacked.alive t (x + 1, y + 2) = b0 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h0)
  have e1 : KnightPacked.alive t (x + 2, y + 1) = b1 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h1)
  have e2 : KnightPacked.alive t (x - 1, y + 2) = b2 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h2)
  have e3 : KnightPacked.alive t (x - 2, y + 1) = b3 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h3)
  have e4 : KnightPacked.alive t (x + 1, y - 2) = b4 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h4)
  have e5 : KnightPacked.alive t (x + 2, y - 1) = b5 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h5)
  have e6 : KnightPacked.alive t (x - 1, y - 2) = b6 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h6)
  have e7 : KnightPacked.alive t (x - 2, y - 1) = b7 := Bool.eq_iff_iff.mpr (by simpa [KnightPacked.alive] using h7)
  rw [KnightBits.birth_iff, or_iff_right hold, KnightPacked.nbCount,
      e0, e1, e2, e3, e4, e5, e6, e7, beq_iff_eq]

lemma gKnown_decomp {g : List (ℕ × ℕ)} {u : ℕ} {a b : ℤ} (hk : gKnown g u a b = true) :
    u < g.length ∧ -46 ≤ a ∧ a ≤ 29 ∧ -15 ≤ b ∧ b ≤ 56 ∧
      (g.getD u (0, 0)).1.testBit (gridIdx a b) = true := by
  rw [gKnown_iff] at hk
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hk
  rw [decide_eq_true_eq] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2⟩

lemma gKnown_2s {m : ℕ} (hm : 5 ≤ m) {u : ℕ} {a b : ℤ}
    (hk : gKnown grid2List u a b = true) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u)) ↔
      gLive grid2List u a b = true := by
  rw [gLive_iff, hk, Bool.true_and]
  obtain ⟨hu, ha1, ha2, hb1, hb2, hbit⟩ := gKnown_decomp hk
  rw [grid2List_length] at hu
  exact grid2_lookup_sound hm u hu a b ha1 ha2 hb1 hb2 hbit

lemma gKnown_2s6 {m : ℕ} (hm : 6 ≤ m) {u : ℕ} {a b : ℤ}
    (hk : gKnown grid2List6 u a b = true) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u)) ↔
      gLive grid2List6 u a b = true := by
  rw [gLive_iff, hk, Bool.true_and]
  obtain ⟨hu, ha1, ha2, hb1, hb2, hbit⟩ := gKnown_decomp hk
  rw [grid2List6_length] at hu
  exact grid2_m6_lookup_sound hm u hu a b ha1 ha2 hb1 hb2 hbit

lemma gKnown_6s_of {m : ℕ} (hm : 5 ≤ m)
    (hneg6 : ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    {u : ℕ} {a b : ℤ} (hk : gKnown grid6List u a b = true) :
    ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u)) ↔
      gLive grid6List u a b = true := by
  rw [gLive_iff, hk, Bool.true_and]
  obtain ⟨hu, ha1, ha2, hb1, hb2, hbit⟩ := gKnown_decomp hk
  rw [grid6List_length] at hu
  exact grid6_lookup_sound_of_neg_b hm hneg6 u hu a b ha1 ha2 hb1 hb2 hbit

lemma gLive_implies_known {g : List (ℕ × ℕ)} {u : ℕ} {a b : ℤ}
    (h : gLive g u a b = true) : gKnown g u a b = true := by
  rw [gLive_iff] at h
  exact (Bool.and_eq_true_iff.mp h).1

lemma gLockedAt_iff (g : List (ℕ × ℕ)) (tau : ℕ) (a b : ℤ) :
    gLockedAt g tau a b =
      (decide (1 ≤ tau) &&
       (gLive g tau a b ||
        gLive g (tau - 1) (a + 1) (b + 2) || gLive g (tau - 1) (a + 2) (b + 1) ||
        gLive g (tau - 1) (a - 1) (b + 2) || gLive g (tau - 1) (a - 2) (b + 1) ||
        gLive g (tau - 1) (a + 1) (b - 2) || gLive g (tau - 1) (a + 2) (b - 1) ||
        gLive g (tau - 1) (a - 1) (b - 2) || gLive g (tau - 1) (a - 2) (b - 1))) := rfl

lemma gLockedAt_decomp {g : List (ℕ × ℕ)} {tau : ℕ} {a b : ℤ} (hlk : gLockedAt g tau a b = true) :
    1 ≤ tau ∧
      ((((((((gLive g tau a b = true ∨
              gLive g (tau - 1) (a + 1) (b + 2) = true) ∨
              gLive g (tau - 1) (a + 2) (b + 1) = true) ∨
              gLive g (tau - 1) (a - 1) (b + 2) = true) ∨
              gLive g (tau - 1) (a - 2) (b + 1) = true) ∨
              gLive g (tau - 1) (a + 1) (b - 2) = true) ∨
              gLive g (tau - 1) (a + 2) (b - 1) = true) ∨
              gLive g (tau - 1) (a - 1) (b - 2) = true) ∨
              gLive g (tau - 1) (a - 2) (b - 1) = true) := by
  rw [gLockedAt_iff] at hlk
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hlk
  rw [decide_eq_true_eq] at h1
  simp only [Bool.or_eq_true] at h2
  exact ⟨h1, h2⟩

lemma gLockedAt_2s {m : ℕ} (hm : 5 ≤ m) {tau : ℕ} {a b : ℤ}
    (hlk : gLockedAt grid2List tau a b = true) :
    KnightSettle.Locked (2 * 2^m + tau) (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) := by
  obtain ⟨htau, hcases⟩ := gLockedAt_decomp hlk
  have hsub : 2 * 2^m + (tau - 1) = (2 * 2^m + tau) - 1 := by omega
  have mk_nb : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
      gLive grid2List (tau - 1) (a + dx) (b + dy) = true →
      KnightSettle.Locked (2 * 2^m + tau) (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) := by
    intro dx dy hst hlv
    right
    refine ⟨(4 * (2 : ℤ)^m + (a + dx), 2 * (2 : ℤ)^m + (b + dy)), ?_, ?_⟩
    · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
      refine ⟨(dx, dy), hst, ?_⟩
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
    · rw [← hsub]
      exact (gKnown_2s hm (gLive_implies_known hlv)).mpr hlv
  rcases hcases with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl ((gKnown_2s hm (gLive_implies_known h)).mpr h)
  · exact mk_nb 1 2 (by decide) h
  · exact mk_nb 2 1 (by decide) h
  · exact mk_nb (-1) 2 (by decide) h
  · exact mk_nb (-2) 1 (by decide) h
  · exact mk_nb 1 (-2) (by decide) h
  · exact mk_nb 2 (-1) (by decide) h
  · exact mk_nb (-1) (-2) (by decide) h
  · exact mk_nb (-2) (-1) (by decide) h

lemma gLockedAt_6s_of {m : ℕ} (hm : 5 ≤ m)
    (hneg6 : ∀ (u : ℕ), u ≤ 3 → ∀ a b : ℤ, (b = -2 ∨ b = -1) →
      3 * (u : ℤ) ≤ b - a → b - a < 64 →
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u) ↔ (b = -2 ∧ a % 2 ≠ 0)))
    {tau : ℕ} {a b : ℤ} (hlk : gLockedAt grid6List tau a b = true) :
    KnightSettle.Locked (6 * 2^m + tau) (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) := by
  obtain ⟨htau, hcases⟩ := gLockedAt_decomp hlk
  have hsub : 6 * 2^m + (tau - 1) = (6 * 2^m + tau) - 1 := by omega
  have mk_nb : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
      gLive grid6List (tau - 1) (a + dx) (b + dy) = true →
      KnightSettle.Locked (6 * 2^m + tau) (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) := by
    intro dx dy hst hlv
    right
    refine ⟨(10 * (2 : ℤ)^m + (a + dx), 8 * (2 : ℤ)^m + (b + dy)), ?_, ?_⟩
    · rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
      refine ⟨(dx, dy), hst, ?_⟩
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
    · rw [← hsub]
      exact (gKnown_6s_of hm hneg6 (gLive_implies_known hlv)).mpr hlv
  rcases hcases with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl ((gKnown_6s_of hm hneg6 (gLive_implies_known h)).mpr h)
  · exact mk_nb 1 2 (by decide) h
  · exact mk_nb 2 1 (by decide) h
  · exact mk_nb (-1) 2 (by decide) h
  · exact mk_nb (-2) 1 (by decide) h
  · exact mk_nb 1 (-2) (by decide) h
  · exact mk_nb 2 (-1) (by decide) h
  · exact mk_nb (-1) (-2) (by decide) h
  · exact mk_nb (-2) (-1) (by decide) h

/-! ## Section 2: `tbl1` Recurrence, `tbl1_sound_2s`, `tbl1_sound_gen`, and `top8_copy` -/

lemma checkTbl1Point_of {td um mv : ℕ} {d : ℤ}
    (htd : td ≤ 11) (hum : um < 16) (hmv : mv ≤ 8)
    (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ)) :
    checkTbl1Point td um mv d = true := by
  have h1 := all_range_of checkTbl1All_ok (by omega : td < 12)
  have h2 := all_range_of h1 hum
  have h3 := all_range_of h2 (by omega : mv < 9)
  have h4 := all_range_of h3 (i := (d - dLo mv).toNat) (by omega)
  rwa [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h4

lemma row_m0_iff (u : ℕ) (a : ℤ) (hdlo : dLo 0 ≤ -2 * a - 2 * (u : ℤ)) :
    KnightPascal.Row u a ↔
      (decide (-2 * a - 2 * (u : ℤ) ≤ 0 ∧ (-(-2 * a - 2 * (u : ℤ))) % 4 = 0) &&
       (((-(-2 * a - 2 * (u : ℤ))) / 4).toNat &&& (u % 16) ==
        ((-(-2 * a - 2 * (u : ℤ))) / 4).toNat)) = true := by
  set d : ℤ := -2 * a - 2 * (u : ℤ)
  rw [← KnightPascal.row_neg u a]
  simp only [dLo, Nat.cast_zero, mul_zero, add_zero] at hdlo
  by_cases hcond : d ≤ 0 ∧ (-d) % 4 = 0
  · rw [decide_eq_true hcond, Bool.true_and, beq_iff_eq]
    let j : ℕ := ((-d) / 4).toNat
    have hj_lt : j < 2^4 := by dsimp only [j]; omega
    have hna : -a = (u : ℤ) - 2 * (j : ℤ) := by dsimp only [j, d] at *; omega
    rw [hna, KnightPascal.row_index, KnightPascal.mask_low hj_lt]
    rfl
  · rw [decide_eq_false hcond, Bool.false_and]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨j, hj, hna⟩
    have hle := hj.le
    exact hcond ⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩

lemma tbl1Bit_out_hi (td um : ℕ) (d : ℤ) (mv : ℕ) (h : 3 * (mv : ℤ) < d) :
    tbl1Bit td um d mv = false := by
  unfold tbl1Bit
  have hf : decide (d ≤ 3 * (mv : ℤ)) = false := decide_eq_false (by omega)
  rw [hf]
  simp

private lemma extract_miss2_m5 (l2 gn2 : ℕ) (hok : checkMiss2_m5N l2 gn2 = true)
    {mv : ℕ} {d : ℤ} {b : ℕ}
    (hmv1 : 1 ≤ mv) (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev1 : ((mv : ℤ) - d) % 2 = 0) (hb60 : b < 60) (hev2 : (b + mv) % 2 = 0)
    (hdom : (8 ≤ (-(b : ℤ) - d) / 2 + (b : ℤ) ∧
             ((-(b : ℤ) - d) / 2 + (b : ℤ) ≤ 10 ∨ b ≤ 1)) ∧
            (b : ℤ) - (-(b : ℤ) - d) / 2 < 64) :
    let u := (b + mv) / 2
    let a := (-(b : ℤ) - d) / 2
    let td := min 11 (63 - ((b : ℤ) - a)).toNat
    gnKnown l2 gn2 u a (b : ℤ) = true ∧
      gnLive l2 gn2 u a (b : ℤ) = tbl1Bit td (u % 16) d mv := by
  unfold checkMiss2_m5N at hok
  have h1 := all_range_of hok (i := mv - 1) (by omega)
  simp only [show mv - 1 + 1 = mv by omega] at h1
  have h2 := all_range_of h1 (i := (d - dLo mv).toNat) (by omega)
  simp only [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h2
  have hpar1 : (((mv : ℤ) - d) % 2 != 0) = false := by rw [hev1]; decide
  rw [if_neg (by rw [hpar1]; decide)] at h2
  have h3 := all_range_of h2 hb60
  have hpar2 : ((b + mv) % 2 != 0) = false := by rw [hev2]; decide
  rw [if_neg (by rw [hpar2]; decide)] at h3
  rw [if_pos (decide_eq_true hdom)] at h3
  simpa only [Bool.and_eq_true, beq_iff_eq] using h3

lemma checkMiss2_m5_point {mv : ℕ} {d : ℤ} {b : ℕ}
    (hmv1 : 1 ≤ mv) (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev1 : ((mv : ℤ) - d) % 2 = 0) (hb60 : b < 60) (hev2 : (b + mv) % 2 = 0)
    (hdom : (8 ≤ (-(b : ℤ) - d) / 2 + (b : ℤ) ∧
             ((-(b : ℤ) - d) / 2 + (b : ℤ) ≤ 10 ∨ b ≤ 1)) ∧
            (b : ℤ) - (-(b : ℤ) - d) / 2 < 64) :
    let u := (b + mv) / 2
    let a := (-(b : ℤ) - d) / 2
    let td := min 11 (63 - ((b : ℤ) - a)).toNat
    gKnown grid2List u a (b : ℤ) = true ∧
      gLive grid2List u a (b : ℤ) = tbl1Bit td (u % 16) d mv :=
  extract_miss2_m5 grid2List.length (packGridNat grid2List) checkMiss2_m5_ok
    hmv1 hmv8 hdlo hdhi hev1 hb60 hev2 hdom

private lemma extract_miss2_m6 (l26 gn26 : ℕ) (hok : checkMiss2_m6N l26 gn26 = true)
    {mv : ℕ} {d : ℤ} {b : ℕ}
    (hmv1 : 1 ≤ mv) (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev1 : ((mv : ℤ) - d) % 2 = 0) (hb60 : b < 60) (hev2 : (b + mv) % 2 = 0)
    (hdom : 8 ≤ (-(b : ℤ) - d) / 2 + (b : ℤ) ∧
            ((-(b : ℤ) - d) / 2 + (b : ℤ) ≤ 10 ∨ b ≤ 1)) :
    let u := (b + mv) / 2
    let a := (-(b : ℤ) - d) / 2
    gnKnown l26 gn26 u a (b : ℤ) = true ∧
      gnLive l26 gn26 u a (b : ℤ) = tbl1Bit 11 (u % 16) d mv := by
  unfold checkMiss2_m6N at hok
  have h1 := all_range_of hok (i := mv - 1) (by omega)
  simp only [show mv - 1 + 1 = mv by omega] at h1
  have h2 := all_range_of h1 (i := (d - dLo mv).toNat) (by omega)
  simp only [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h2
  have hpar1 : (((mv : ℤ) - d) % 2 != 0) = false := by rw [hev1]; decide
  rw [if_neg (by rw [hpar1]; decide)] at h2
  have h3 := all_range_of h2 hb60
  have hpar2 : ((b + mv) % 2 != 0) = false := by rw [hev2]; decide
  rw [if_neg (by rw [hpar2]; decide)] at h3
  rw [if_pos (decide_eq_true hdom)] at h3
  simpa only [Bool.and_eq_true, beq_iff_eq] using h3

lemma checkMiss2_m6_point {mv : ℕ} {d : ℤ} {b : ℕ}
    (hmv1 : 1 ≤ mv) (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev1 : ((mv : ℤ) - d) % 2 = 0) (hb60 : b < 60) (hev2 : (b + mv) % 2 = 0)
    (hdom : 8 ≤ (-(b : ℤ) - d) / 2 + (b : ℤ) ∧
            ((-(b : ℤ) - d) / 2 + (b : ℤ) ≤ 10 ∨ b ≤ 1)) :
    let u := (b + mv) / 2
    let a := (-(b : ℤ) - d) / 2
    gKnown grid2List6 u a (b : ℤ) = true ∧
      gLive grid2List6 u a (b : ℤ) = tbl1Bit 11 (u % 16) d mv :=
  extract_miss2_m6 grid2List6.length (packGridNat grid2List6) checkMiss2_m6_ok
    hmv1 hmv8 hdlo hdhi hev1 hb60 hev2 hdom

lemma dLo_step_unrefl {mv : ℕ} {d dx dy : ℤ}
    (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hst : (dx, dy) ∈ steps)
    (hmq0 : 0 ≤ (mv : ℤ) - 2 - dy) :
    dLo ((mv : ℤ) - 2 - dy).toNat ≤ d - (2 * dx + dy) ∧
      ((mv : ℤ) - 2 - dy).toNat ≤ 8 := by
  unfold dLo at hdlo ⊢
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hst
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

lemma dLo_step_refl {mv td : ℕ} {d dx dy : ℤ}
    (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hst : (dx, dy) ∈ steps)
    (hmq0 : 0 ≤ (mv : ℤ) - 3 - (td : ℤ) - dx) :
    dLo ((mv : ℤ) - 3 - (td : ℤ) - dx).toNat ≤ d + 1 + (td : ℤ) - dx - 2 * dy ∧
      ((mv : ℤ) - 3 - (td : ℤ) - dx).toNat ≤ 8 := by
  unfold dLo at hdlo ⊢
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hst
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem tbl1_sound_2s {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (a b : ℤ)
    (hab : 8 ≤ a + b) (hb0 : 0 ≤ b)
    (hba : b - a < 2 * (2 : ℤ)^m)
    (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * a - b) :
    let s := (2 : ℤ)^m
    let mv := (2 * (u : ℤ) - b).toNat
    let td := min 11 (2 * s - 1 - (b - a)).toNat
    ((4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + u)) ↔
      tbl1Bit td (u % 16) (-2 * a - b) mv = true := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u generalizing a b with
  | zero =>
    intro s mv td
    have hs_def : s = (2 : ℤ)^m := rfl
    have hmv_def : mv = (2 * ((0 : ℕ) : ℤ) - b).toNat := rfl
    have hb_eq : b = 0 := by omega
    have hmv_eq : mv = 0 := by omega
    rw [← hmv_def] at hdlo
    by_cases hdhi : 3 * (mv : ℤ) < -2 * a - b
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      rw [show 2 * 2^m + 0 = 2^(m + 1) + 0 by rw [pow_succ]; ring]
      exact KnightDiamond.d2_empty (by omega : 4 ≤ m) 0 a b (by omega) (by omega) (by omega)
    · have hpt := checkTbl1Point_of (td := td) (um := 0) (mv := mv) (d := -2 * a - b)
        (Nat.min_le_left _ _) (by decide) (by omega) hdlo (by omega)
      unfold checkTbl1Point at hpt
      rw [show (mv == 0) = true by rw [hmv_eq]; rfl, if_pos rfl, beq_iff_eq, Nat.zero_mod] at hpt
      have hcell0 : (4 * s + a, 2 * s + b) = (4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + 2 * ((0 : ℕ) : ℤ)) :=
        Prod.ext rfl (by rw [hs_def, hb_eq]; ring)
      rw [Nat.zero_mod, hpt, hcell0,
          row_b2u_2s (by omega : 4 ≤ m) 0 a (by omega) (by omega)]
      have hdlo0 : dLo 0 ≤ -2 * a - 2 * ((0 : ℕ) : ℤ) := by rw [hmv_eq] at hdlo; omega
      have hrm := row_m0_iff 0 a hdlo0
      rw [hrm]
      simp only [hb_eq, Nat.cast_zero, mul_zero, Nat.zero_mod]
  | succ v ih =>
    intro s mv td
    have hs_def : s = (2 : ℤ)^m := rfl
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    set u := v + 1
    have huZ : (u : ℤ) = (v : ℤ) + 1 := hv1Z
    set d : ℤ := -2 * a - b
    have hd_def : d = -2 * a - b := rfl
    have hmv_def : mv = (2 * (u : ℤ) - b).toNat := rfl
    have hmvZ : (mv : ℤ) = 2 * (u : ℤ) - b := Int.toNat_of_nonneg (by omega)
    rw [← hmv_def] at hdlo
    have hdlo_val : -54 + 5 * (mv : ℤ) ≤ -2 * a - b := hdlo
    by_cases hdhi : 3 * (mv : ℤ) < d
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      rw [show 2 * 2^m + u = 2^(m + 1) + u by rw [pow_succ]; ring]
      exact KnightDiamond.d2_empty (by omega : 4 ≤ m) u a b (by omega) (by omega) (by omega)
    have hpt := checkTbl1Point_of (td := td) (um := u % 16) (mv := mv) (d := d)
      (Nat.min_le_left _ _) (Nat.mod_lt _ (by decide)) (by omega) hdlo (by omega)
    by_cases hmv0_case : mv = 0
    · unfold checkTbl1Point at hpt
      rw [show (mv == 0) = true by rw [hmv0_case]; rfl, if_pos rfl, beq_iff_eq,
          Nat.mod_mod] at hpt
      have hb2u : b = 2 * (u : ℤ) := by omega
      have hdlo0 : dLo 0 ≤ -2 * a - 2 * (u : ℤ) := by rw [hmv0_case] at hdlo; omega
      have hrm := row_m0_iff u a hdlo0
      have hd2u : d = -2 * a - 2 * (u : ℤ) := by omega
      rw [hpt, hb2u, row_b2u_2s (by omega : 4 ≤ m) u a (by omega) (by omega), hrm, hd2u]
    have hmv_ge1 : 1 ≤ mv := by omega
    by_cases hbase : a + b ≤ 10 ∨ b ≤ 1
    · let bn : ℕ := b.toNat
      have hbnZ : (bn : ℤ) = b := Int.toNat_of_nonneg hb0
      have hbn60 : bn < 60 := by omega
      have hev1 : ((mv : ℤ) - d) % 2 = 0 := by omega
      have hev2 : (bn + mv) % 2 = 0 := by omega
      have hu_eq : (bn + mv) / 2 = u := by omega
      have ha_eq : (-(bn : ℤ) - d) / 2 = a := by omega
      by_cases hm5 : m = 5
      · subst hm5
        have hs_val : s = 32 := by rw [hs_def]; norm_num
        have hm5p := checkMiss2_m5_point hmv_ge1 (by omega) hdlo (by omega) hev1 hbn60 hev2
          ⟨⟨by rw [ha_eq, hbnZ]; exact hab, by rw [ha_eq, hbnZ]; omega⟩,
           by rw [ha_eq, hbnZ]; omega⟩
        dsimp only at hm5p
        rw [hu_eq, ha_eq, hbnZ, show (63 - (b - a)).toNat = (2 * s - 1 - (b - a)).toNat by rw [hs_val]; rfl] at hm5p
        exact (gKnown_2s (by decide) hm5p.1).trans (by rw [hm5p.2])
      · have hm6 : 6 ≤ m := by omega
        have hs64 : (64 : ℤ) ≤ s := by rw [hs_def]; exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm6
        have hba78 : b - a ≤ 78 := by omega
        have htd11 : td = 11 := by dsimp only [td]; omega
        have hm6p := checkMiss2_m6_point hmv_ge1 (by omega) hdlo (by omega) hev1 hbn60 hev2
          ⟨by rw [ha_eq, hbnZ]; exact hab, by rw [ha_eq, hbnZ]; omega⟩
        dsimp only at hm6p
        rw [hu_eq, ha_eq, hbnZ] at hm6p
        rw [htd11]
        exact (gKnown_2s6 hm6 hm6p.1).trans (by rw [hm6p.2])
    -- Inductive case: 11 <= a + b and 2 <= b
    have hab11 : 11 ≤ a + b := by omega
    have hb2 : 2 ≤ b := by omega
    unfold checkTbl1Point at hpt
    rw [show (mv == 0) = false by exact beq_eq_false_iff_ne.mpr hmv0_case, if_neg (by decide),
        if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    dsimp only at hpt
    have hup_eq : ((u % 16) + 15) % 16 = v % 16 := by dsimp only [u]; omega
    rw [hup_eq] at hpt
    have hold_iff : ((4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + v)) ↔
        (if 2 ≤ mv then tbl1Bit td (v % 16) d (mv - 2) else false) = true := by
      by_cases hmv2 : 2 ≤ mv
      · rw [if_pos hmv2]
        have hmv2_eq : (2 * (v : ℤ) - b).toNat = mv - 2 := by omega
        have hih := ih a b hab hb0 hba (by omega) (by omega)
          (by rw [hmv2_eq]; unfold dLo at hdlo ⊢; omega)
        dsimp only at hih
        rwa [hmv2_eq] at hih
      · rw [if_neg hmv2]
        simp only [Bool.false_eq_true, iff_false]
        exact upper_2s (by omega : 4 ≤ m) v a b (by omega) (by omega) (by omega)
    by_cases hpar_wrong : (((mv : ℤ) + d) / 2) % 2 ≠ 0
    · rw [if_pos (decide_eq_true hpar_wrong), beq_iff_eq] at hpt
      have hcast_t : (((2 * 2^m + v) + 1 : ℕ) : ℤ) = 2 * s + (u : ℤ) := by
        rw [hs_def, show (2 * 2^m + v) + 1 = 2 * 2^m + u by omega]; push_cast; ring
      rw [hpt, show 2 * 2^m + u = (2 * 2^m + v) + 1 by dsimp only [u]; omega,
          mem_succ_iff_of_wrong_par (by rw [hcast_t]; omega)]
      exact hold_iff
    rw [if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    by_cases halready : (decide (2 ≤ mv) && tbl1Bit td (v % 16) d (mv - 2)) = true
    · rw [if_pos halready, beq_iff_eq] at hpt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at halready
      have hlive_v : (4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + v) := by
        rw [hold_iff, if_pos halready.1]; exact halready.2
      exact iff_of_true (KnightBits.gen_le (by dsimp only [u]; omega) hlive_v) hpt
    rw [if_neg halready, beq_iff_eq] at hpt
    have hdead_v : (4 * s + a, 2 * s + b) ∉ gen (2 * 2^m + v) := by
      rw [hold_iff]
      by_cases h2 : 2 ≤ mv
      · rw [if_pos h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at halready
        exact halready h2
      · rw [if_neg h2]; decide
    have hnb : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
        (((4 * s + a + dx, 2 * s + b + dy) ∈ gen (2 * 2^m + v)) ↔
          tbl1NbVal td (v % 16) mv d dx dy = true) := by
      intro dx dy hst
      have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
                  (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
        simpa [steps] using hst
      let aq := a + dx
      let bq := b + dy
      have hpt_eq : (4 * s + a + dx, 2 * s + b + dy) = (4 * s + aq, 2 * s + bq) :=
        Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
      rw [hpt_eq]
      have habq : 8 ≤ aq + bq := by dsimp only [aq, bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
      have hbq0 : 0 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
      unfold tbl1NbVal
      dsimp only
      set rem : ℤ := (td : ℤ) - (dy - dx)
      by_cases hc1 : (decide (td < 11) && decide (rem = -1)) = true
      · rw [if_pos hc1]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        simp only [Bool.false_eq_true, iff_false]
        have hdiag_eq : 4 * s + aq = 2 * s + bq := by
          dsimp only [td, rem, aq, bq] at hc1 ⊢; omega
        rw [hdiag_eq]
        exact diagonal_dark (2 * 2^m + v) (2 * s + bq) (by omega)
      rw [if_neg hc1]
      by_cases hc2 : (decide (td < 11) && decide (rem < -1)) = true
      · rw [if_pos hc2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
        have htdZ : (td : ℤ) = 2 * s - 1 - (b - a) := by dsimp only [td] at hc2 ⊢; omega
        let aq' := bq - 2 * s
        let bq' := aq + 2 * s
        have hsw : ((4 * s + aq, 2 * s + bq) ∈ gen (2 * 2^m + v)) ↔
            ((4 * s + aq', 2 * s + bq') ∈ gen (2 * 2^m + v)) := by
          rw [← gen_sw (2 * 2^m + v) (4 * s + aq) (2 * s + bq)]
          have heq : (2 * s + bq, 4 * s + aq) = (4 * s + aq', 2 * s + bq') :=
            Prod.ext (by dsimp only [aq']; ring) (by dsimp only [bq']; ring)
          rw [heq]
        rw [hsw]
        set mq : ℤ := (mv : ℤ) - 3 - (td : ℤ) - dx
        have hmq_eq : mq = 2 * (v : ℤ) - bq' := by
          dsimp only [mq, bq', aq]; omega
        have hdq_eq : d + 1 + (td : ℤ) - dx - 2 * dy = -2 * aq' - bq' := by
          dsimp only [d, aq', bq', aq, bq] at htdZ ⊢; omega
        have hba' : bq' - aq' < 2 * s := by
          dsimp only [aq', bq', aq, bq, rem] at hc2 htdZ ⊢; omega
        have htdq_eq : min 11 (-2 - rem).toNat = min 11 (2 * s - 1 - (bq' - aq')).toNat := by
          congr 1; dsimp only [rem, aq', bq', aq, bq] at htdZ ⊢; omega
        have habq' : 8 ≤ aq' + bq' := by dsimp only [aq', bq']; omega
        have hbq0' : 0 ≤ bq' := by
          dsimp only [bq', aq]
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
        by_cases hmq0 : 0 ≤ mq
        · rw [if_pos hmq0, htdq_eq, hdq_eq]
          have hmq_nat : mq.toNat = (2 * (v : ℤ) - bq').toNat := by rw [hmq_eq]
          have hdlo_q := (dLo_step_refl (by omega) hdlo hst hmq0).1
          change dLo mq.toNat ≤ _ at hdlo_q
          rw [hdq_eq, hmq_nat] at hdlo_q
          have hih := ih aq' bq' habq' hbq0' hba' (by omega)
            (by have := (dLo_step_refl (by omega) hdlo hst hmq0).2; omega) hdlo_q
          dsimp only at hih
          rwa [hmq_nat]
        · rw [if_neg hmq0]
          simp only [Bool.false_eq_true, iff_false]
          exact upper_2s (by omega : 4 ≤ m) v aq' bq' (by omega) (by omega) (by omega)
      rw [if_neg hc2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
      have hba_q : bq - aq < 2 * s := by
        dsimp only [td, rem, aq, bq] at hc1 hc2 ⊢; omega
      set mq : ℤ := (mv : ℤ) - 2 - dy
      have hmq_eq : mq = 2 * (v : ℤ) - bq := by dsimp only [mq, bq]; omega
      have hdq_eq : d - (2 * dx + dy) = -2 * aq - bq := by dsimp only [d, aq, bq]; ring
      by_cases hmq0 : 0 ≤ mq
      · rw [if_pos hmq0, hdq_eq]
        have hmq_nat : mq.toNat = (2 * (v : ℤ) - bq).toNat := by rw [hmq_eq]
        have hdlo_q := (dLo_step_unrefl (by omega) hdlo hst hmq0).1
        change dLo mq.toNat ≤ _ at hdlo_q
        rw [hdq_eq, hmq_nat] at hdlo_q
        have hih := ih aq bq habq hbq0 hba_q (by omega)
          (by have := (dLo_step_unrefl (by omega) hdlo hst hmq0).2; omega) hdlo_q
        dsimp only at hih
        rw [hmq_nat]
        by_cases htd11 : td = 11
        · rw [show (td == 11) = true by rw [htd11]; rfl, if_pos rfl]
          have hge7 : 7 ≤ min 11 (2 * s - 1 - (bq - aq)).toNat := by
            dsimp only [td, aq, bq] at htd11 ⊢; rcases hst' with h|h|h|h|h|h|h|h <;> omega
          rwa [tbl1Bit_ge7 _ _ _ _ hge7] at hih
        · rw [show (td == 11) = false by exact beq_eq_false_iff_ne.mpr htd11, if_neg (by decide)]
          have hrem_eq : rem.toNat = (2 * s - 1 - (bq - aq)).toNat := by
            dsimp only [td, rem, aq, bq] at htd11 hc1 hc2 ⊢; omega
          rwa [hrem_eq]
      · rw [if_neg hmq0]
        simp only [Bool.false_eq_true, iff_false]
        exact upper_2s (by omega : 4 ≤ m) v aq bq (by omega) (by omega) (by omega)
    rw [hpt, show 2 * 2^m + u = (2 * 2^m + v) + 1 by dsimp only [u]; omega]
    exact step_iff_of_nb_eq hdead_v
      (hnb 1 2 (by decide)) (hnb 2 1 (by decide)) (hnb (-1) 2 (by decide)) (hnb (-2) 1 (by decide))
      (hnb 1 (-2) (by decide)) (hnb 2 (-1) (by decide)) (hnb (-1) (-2) (by decide)) (hnb (-2) (-1) (by decide))

lemma checkTbl1Gen04_point {u mv : ℕ} {d : ℤ}
    (hu : u ≤ 4) (hmv : mv ≤ 8) (hbmv : mv ≤ 2 * u)
    (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev : (-(2 * (u : ℤ) - (mv : ℤ)) - d) % 2 = 0) :
    let b : ℤ := 2 * (u : ℤ) - (mv : ℤ)
    let a : ℤ := (-b - d) / 2
    (KnightPacked.packed u).testBit (KnightPacked.sqBit a b) = tbl1Bit 11 (u % 16) d mv := by
  have h0 := checkTbl1Gen04_ok
  unfold checkTbl1Gen04 at h0
  have h1 := all_range_of h0 (by omega : u < 5)
  have h2 := all_range_of h1 (by omega : mv < 9)
  rw [if_neg (by omega : ¬(2 * u < mv))] at h2
  have h3 := all_range_of h2 (i := (d - dLo mv).toNat) (by omega)
  rw [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h3
  have hp : ((-(2 * (u : ℤ) - (mv : ℤ)) - d) % 2 != 0) = false := by rw [hev]; decide
  rw [if_neg (by rw [hp]; decide)] at h3
  exact beq_iff_eq.mp h3

theorem tbl1_sound_gen (u : ℕ) (a b : ℤ)
    (hb0 : 0 ≤ b) (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * a - b) :
    let mv := (2 * (u : ℤ) - b).toNat
    ((a, b) ∈ gen u) ↔ tbl1Bit 11 (u % 16) (-2 * a - b) mv = true := by
  induction u generalizing a b with
  | zero =>
    intro mv
    have hb_eq : b = 0 := by omega
    have hmv_eq : mv = 0 := by dsimp only [mv]; omega
    by_cases hdhi : 3 * (mv : ℤ) < -2 * a - b
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      intro hmem
      have := gen_diff_le_3u 0 a b hmem
      dsimp only [mv] at hmv_eq hdhi
      omega
    · have hgu := checkTbl1Gen04_point (u := 0) (mv := mv) (d := -2 * a - b)
        (by decide) (by omega) (by omega) hdlo (by omega) (by omega)
      dsimp only at hgu
      have hba_eq : (-(2 * ((0 : ℕ) : ℤ) - (mv : ℤ)) - (-2 * a - b)) / 2 = a ∧
          2 * ((0 : ℕ) : ℤ) - (mv : ℤ) = b := by dsimp only [mv] at hmv_eq; omega
      rw [hba_eq.1, hba_eq.2] at hgu
      unfold dLo at hdlo
      rw [KnightPacked.readPacked 0 a b (by omega) (by omega)] at hgu
      rw [← hgu]
      simp [KnightPacked.alive]
  | succ v ih =>
    intro mv
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    set u := v + 1
    have huZ : (u : ℤ) = (v : ℤ) + 1 := hv1Z
    set d : ℤ := -2 * a - b
    have hd_def : d = -2 * a - b := rfl
    have hmv_def : mv = (2 * (u : ℤ) - b).toNat := rfl
    have hmvZ : (mv : ℤ) = 2 * (u : ℤ) - b := Int.toNat_of_nonneg (by omega)
    rw [← hmv_def] at hdlo
    have hdlo_val : -54 + 5 * (mv : ℤ) ≤ -2 * a - b := hdlo
    by_cases hdhi : 3 * (mv : ℤ) < d
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      intro hmem
      have := gen_diff_le_3u u a b hmem
      omega
    by_cases hu4 : u ≤ 4
    · have hgu := checkTbl1Gen04_point (u := u) (mv := mv) (d := d)
        hu4 (by omega) (by omega) hdlo (by omega) (by omega)
      dsimp only at hgu
      have hba_eq : (-(2 * (u : ℤ) - (mv : ℤ)) - d) / 2 = a ∧
          2 * (u : ℤ) - (mv : ℤ) = b := by omega
      rw [hba_eq.1, hba_eq.2] at hgu
      unfold dLo at hdlo
      rw [KnightPacked.readPacked u a b (by omega) (by omega)] at hgu
      rw [← hgu]
      simp [KnightPacked.alive]
    -- Now u >= 5, so b = 2*u - mv >= 10 - 8 = 2!
    have hb2 : 2 ≤ b := by omega
    have hpt := checkTbl1Point_of (td := 11) (um := u % 16) (mv := mv) (d := d)
      le_rfl (Nat.mod_lt _ (by decide)) (by omega) hdlo (by omega)
    by_cases hmv0_case : mv = 0
    · unfold checkTbl1Point at hpt
      rw [show (mv == 0) = true by rw [hmv0_case]; rfl, if_pos rfl, beq_iff_eq,
          Nat.mod_mod] at hpt
      have hb2u : b = 2 * (u : ℤ) := by omega
      have hdlo0 : dLo 0 ≤ -2 * a - 2 * (u : ℤ) := by rw [hmv0_case] at hdlo; omega
      have hrm := row_m0_iff u a hdlo0
      have hd2u : d = -2 * a - 2 * (u : ℤ) := by omega
      rw [hpt, hb2u, ← gen_sw u a (2 * (u : ℤ)),
          KnightPascal.vertical (t := u) (p := (2 * (u : ℤ), a)) rfl, hrm, hd2u]
    unfold checkTbl1Point at hpt
    rw [show (mv == 0) = false by exact beq_eq_false_iff_ne.mpr hmv0_case, if_neg (by decide),
        if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    dsimp only at hpt
    have hup_eq : ((u % 16) + 15) % 16 = v % 16 := by dsimp only [u]; omega
    rw [hup_eq] at hpt
    have hold_iff : ((a, b) ∈ gen v) ↔
        (if 2 ≤ mv then tbl1Bit 11 (v % 16) d (mv - 2) else false) = true := by
      by_cases hmv2 : 2 ≤ mv
      · rw [if_pos hmv2]
        have hmv2_eq : (2 * (v : ℤ) - b).toNat = mv - 2 := by omega
        have hih := ih a b hb0 (by omega) (by omega)
          (by rw [hmv2_eq]; unfold dLo at hdlo ⊢; omega)
        dsimp only at hih
        rwa [hmv2_eq] at hih
      · rw [if_neg hmv2]
        simp only [Bool.false_eq_true, iff_false]
        intro hmem
        have hext := (KnightBits.extent hmem).2.2.2
        dsimp only at hext
        omega
    by_cases hpar_wrong : (((mv : ℤ) + d) / 2) % 2 ≠ 0
    · rw [if_pos (decide_eq_true hpar_wrong), beq_iff_eq] at hpt
      have hu_succZ : (((v + 1 : ℕ) : ℤ)) = (u : ℤ) := rfl
      rw [hpt, show u = v + 1 from rfl,
          mem_succ_iff_of_wrong_par (by rw [hu_succZ]; omega)]
      exact hold_iff
    rw [if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    by_cases halready : (decide (2 ≤ mv) && tbl1Bit 11 (v % 16) d (mv - 2)) = true
    · rw [if_pos halready, beq_iff_eq] at hpt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at halready
      have hlive_v : (a, b) ∈ gen v := by
        rw [hold_iff, if_pos halready.1]; exact halready.2
      exact iff_of_true (KnightBits.gen_le (Nat.le_succ _) hlive_v) hpt
    rw [if_neg halready, beq_iff_eq] at hpt
    have hdead_v : (a, b) ∉ gen v := by
      rw [hold_iff]
      by_cases h2 : 2 ≤ mv
      · rw [if_pos h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at halready
        exact halready h2
      · rw [if_neg h2]; decide
    have hnb : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
        (((a + dx, b + dy) ∈ gen v) ↔ tbl1NbVal 11 (v % 16) mv d dx dy = true) := by
      intro dx dy hst
      have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
                  (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
        simpa [steps] using hst
      unfold tbl1NbVal
      simp only [show decide (11 < 11) = false by decide, Bool.false_and, Bool.false_eq_true,
        if_false, beq_self_eq_true, if_true]
      let aq := a + dx
      let bq := b + dy
      have hbq0 : 0 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
      set mq : ℤ := (mv : ℤ) - 2 - dy
      have hmq_eq : mq = 2 * (v : ℤ) - bq := by dsimp only [mq, bq]; omega
      have hdq_eq : d - (2 * dx + dy) = -2 * aq - bq := by dsimp only [d, aq, bq]; ring
      by_cases hmq0 : 0 ≤ mq
      · rw [if_pos hmq0, hdq_eq]
        have hmq_nat : mq.toNat = (2 * (v : ℤ) - bq).toNat := by rw [hmq_eq]
        have hdlo_q := (dLo_step_unrefl (by omega) hdlo hst hmq0).1
        change dLo mq.toNat ≤ _ at hdlo_q
        rw [hdq_eq, hmq_nat] at hdlo_q
        have hih := ih aq bq hbq0 (by omega)
          (by have := (dLo_step_unrefl (by omega) hdlo hst hmq0).2; omega) hdlo_q
        dsimp only at hih
        rwa [hmq_nat]
      · rw [if_neg hmq0]
        simp only [Bool.false_eq_true, iff_false]
        intro hmem
        have hext := (KnightBits.extent hmem).2.2.2
        dsimp only [bq] at hmq_eq hext
        omega
    rw [hpt]
    exact step_iff_of_nb_eq hdead_v
      (hnb 1 2 (by decide)) (hnb 2 1 (by decide)) (hnb (-1) 2 (by decide)) (hnb (-2) 1 (by decide))
      (hnb 1 (-2) (by decide)) (hnb 2 (-1) (by decide)) (hnb (-1) (-2) (by decide)) (hnb (-2) (-1) (by decide))

/-! ## Section 3: `top8_copy` -/

theorem top8_copy {m : ℕ} (hm : 5 ≤ m) (U : ℕ) (hU : U < 4 * 2^m) (x y : ℤ)
    (hy0 : 0 ≤ y) (hmv0 : y ≤ 2 * (U : ℤ)) (hmv8 : 2 * (U : ℤ) - y ≤ 8)
    (hxy11 : 11 ≤ x + y) (hba : 2 * (U : ℤ) < 4 * (2 : ℤ)^m + x) :
    ((x, y) ∈ gen U) ↔ ((8 * (2 : ℤ)^m + x, 4 * (2 : ℤ)^m + y) ∈ gen (4 * 2^m + U)) := by
  set s := (2 : ℤ)^m
  have hs_def : s = (2 : ℤ)^m := rfl
  have hg2 : Gates (2^(m + 2)) := KnightGate.gates (by omega) KnightGate.sound
  have hpow2N : 4 * 2^m = 2^(m + 2) := by rw [pow_succ, pow_succ]; ring
  have hpow1N : 4 * 2^m = 2 * 2^(m + 1) := by rw [pow_succ]; ring
  have hpow1Z : (2 : ℤ)^(m + 1) = 2 * (2 : ℤ)^m := by rw [pow_succ]; ring
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have htip2 : ∀ px py : ℤ, (px, py) + tip (2^(m + 2)) = (8 * (2 : ℤ)^m + px, 4 * (2 : ℤ)^m + py) := by
    intro px py
    unfold tip
    rw [← hpow2N]
    push_cast
    exact Prod.ext (by dsimp only [Prod.fst_add]; ring) (by dsimp only [Prod.snd_add]; ring)
  have hsh1 : ∀ px py : ℤ, (8 * (2 : ℤ)^m + px, 4 * (2 : ℤ)^m + py) =
      (4 * (2 : ℤ)^(m + 1) + px, 2 * (2 : ℤ)^(m + 1) + py) := by
    intro px py
    rw [hpow1Z]
    exact Prod.ext (by ring) (by ring)
  induction U generalizing x y with
  | zero =>
    have hy_eq : y = 0 := by omega
    have hx_pos : 11 ≤ x := by omega
    have hcone := KnightUnguarded.copy_lt (n := m + 2) (by omega) hg2 0
      (by rw [← hpow2N]; omega) (x, y) (by dsimp only; omega) (by dsimp only; omega)
    unfold Agree at hcone
    rw [htip2, ← hpow2N] at hcone
    exact hcone
  | succ V ih =>
    set U := V + 1
    have hUZ : (U : ℤ) = (V : ℤ) + 1 := by dsimp only [U]; push_cast; ring
    by_cases hcone1 : y ≤ 2 * x
    · have hcone := KnightUnguarded.copy_lt (n := m + 2) (by omega) hg2 U
        (by rw [← hpow2N]; exact hU) (x, y) (by dsimp only; omega) (by dsimp only; omega)
      unfold Agree at hcone
      rw [htip2, ← hpow2N] at hcone
      exact hcone
    have hy8 : 8 ≤ y := by omega
    by_cases hy2U : y = 2 * (U : ℤ)
    · rw [hy2U, ← gen_sw U x (2 * (U : ℤ)),
          KnightPascal.vertical (t := U) (p := (2 * (U : ℤ), x)) rfl,
          hsh1, hpow1N]
      by_cases hx_lo : -(U : ℤ) ≤ x
      · exact (row_b2u_2s (m := m + 1) (by omega) U x hx_lo (by rw [hpow1Z]; omega)).symm
      · have hnr : ¬ KnightPascal.Row U x := by
          intro hr; have := hr.bounds; omega
        refine iff_of_false hnr ?_
        rw [show 2 * 2^(m + 1) + U = 2^(m + 2) + U by rw [pow_succ]; ring]
        exact KnightDiamond.d2_empty (m := m + 1) (by omega) U x (2 * (U : ℤ))
          (by omega) (by omega) (by rw [hpow1Z]; omega)
    have hV_y : y ≤ 2 * (V : ℤ) + 1 := by omega
    have hold_agree : ((x, y) ∈ gen V) ↔ ((8 * s + x, 4 * s + y) ∈ gen (4 * 2^m + V)) := by
      by_cases hleV : y ≤ 2 * (V : ℤ)
      · exact ih (by dsimp only [U] at hU; omega) x y hy0 hleV
          (by omega) hxy11 (by omega)
      · have hy_gt : 2 * (V : ℤ) < y := by omega
        refine iff_of_false
          (fun hm => by have := (KnightBits.extent hm).2.2.2; dsimp only at this; omega) ?_
        rw [hsh1, hpow1N]
        exact upper_2s (m := m + 1) (by omega) V x y (by omega) hy_gt
          (by rw [hpow1Z]; omega)
    have hnb_agree : ∀ q ∈ nbrs (x, y),
        ((q ∈ gen V) ↔ ((q + tip (2^(m + 2))) ∈ gen (2^(m + 2) + V))) := by
      rintro ⟨xq, yq⟩ hqn
      rw [htip2, ← hpow2N]
      have hstep := (mem_nbrs' (xq, yq) (x, y)).mp hqn
      clear hqn
      dsimp only at hstep
      have hyq0 : 6 ≤ yq := by rcases hstep with h|h|h|h|h|h|h|h <;> omega
      have hxyq8 : 8 ≤ xq + yq := by rcases hstep with h|h|h|h|h|h|h|h <;> omega
      have hba_q : 2 * (V : ℤ) < 4 * s + xq := by
        rcases hstep with h|h|h|h|h|h|h|h <;> omega
      by_cases hmq0 : yq ≤ 2 * (V : ℤ)
      · have hmq8 : 2 * (V : ℤ) - yq ≤ 8 := by
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        by_cases hxyq11 : 11 ≤ xq + yq
        · exact ih (by dsimp only [U] at hU; omega) xq yq (by omega) hmq0 hmq8 hxyq11 hba_q
        · by_cases hcone_q : yq ≤ 2 * xq
          · have hcone := KnightUnguarded.copy_lt (n := m + 2) (by omega) hg2 V
              (by rw [← hpow2N]; dsimp only [U] at hU; omega) (xq, yq)
              (by dsimp only; omega) (by dsimp only; omega)
            unfold Agree at hcone
            rw [htip2, ← hpow2N] at hcone
            exact hcone
          · have hdlo_q : dLo (2 * (V : ℤ) - yq).toNat ≤ -2 * xq - yq := by
              unfold dLo; omega
            have hg_iff := tbl1_sound_gen V xq yq (by omega) hmq0 hmq8 hdlo_q
            dsimp only at hg_iff
            by_cases hdhi_q : 3 * ((2 * (V : ℤ) - yq).toNat : ℤ) < -2 * xq - yq
            · rw [tbl1Bit_out_hi _ _ _ _ hdhi_q] at hg_iff
              simp only [Bool.false_eq_true, iff_false] at hg_iff
              refine iff_of_false hg_iff ?_
              rw [hsh1, show 4 * 2^m + V = 2^(m + 2) + V by rw [hpow2N]]
              exact KnightDiamond.d2_empty (m := m + 1) (by omega) V xq yq
                (by omega) (by omega) (by rw [hpow1Z]; omega)
            · have hba78 : yq - xq ≤ 78 := by omega
              have h2s_iff := tbl1_sound_2s (m := m + 1) (by omega) V xq yq
                hxyq8 (by omega) (by rw [hpow1Z]; omega)
                hmq0 hmq8 hdlo_q
              dsimp only at h2s_iff
              have htd11 : min 11 (2 * (2 : ℤ)^(m + 1) - 1 - (yq - xq)).toNat = 11 := by
                rw [hpow1Z]; omega
              rw [htd11, ← hsh1, ← hpow1N] at h2s_iff
              exact hg_iff.trans h2s_iff.symm
      · have hyq_gt : 2 * (V : ℤ) < yq := by omega
        refine iff_of_false
          (fun hm => by have := (KnightBits.extent hm).2.2.2; dsimp only at this; omega) ?_
        rw [hsh1, hpow1N]
        exact upper_2s (m := m + 1) (by omega) V xq yq (by omega) hyq_gt
          (by rw [hpow1Z]; omega)
    have htog := KnightCopy.together (s := 2^(m + 2)) (t := V) (p := (x, y))
      (by unfold Agree; rwa [htip2, ← hpow2N]) hnb_agree
    unfold Agree at htog
    rwa [htip2, ← hpow2N] at htog

/-! ## Section 4: `row_two_pow_sub_24`, `c1_strip_ok`, `corner_sound`, and `neg_b_6s` -/

lemma row_two_pow_sub_24 {m : ℕ} (hm : 5 ≤ m) (y : ℤ) :
    KnightPascal.Row (2 * 2^m - 24) y ↔
      -(2 * (2 : ℤ)^m - 24) ≤ y ∧ y ≤ 2 * (2 : ℤ)^m - 24 ∧
        (y % 64 = 24 ∨ y % 64 = 40) := by
  have hpos : 2 ≤ (2 : ℕ)^(m - 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 4)
  have hpowN : 2 * 2^m = 32 * 2^(m - 4) := by
    calc 2 * 2^m = 2 * 2^((m - 4) + 4) := by rw [Nat.sub_add_cancel (by omega : 4 ≤ m)]
      _ = 32 * 2^(m - 4) := by rw [pow_add]; ring
  have hpowZ : 2 * (2 : ℤ)^m = 32 * (2 : ℤ)^(m - 4) := by
    calc 2 * (2 : ℤ)^m = 2 * (2 : ℤ)^((m - 4) + 4) := by rw [Nat.sub_add_cancel (by omega : 4 ≤ m)]
      _ = 32 * (2 : ℤ)^(m - 4) := by rw [pow_add]; ring
  have heven : (2 : ℤ)^(m - 4) % 2 = 0 := by
    have hd : (2 : ℤ)^1 ∣ (2 : ℤ)^(m - 4) := pow_dvd_pow 2 (by omega : 1 ≤ m - 4)
    rw [pow_one] at hd
    exact Int.emod_eq_zero_of_dvd hd
  have hfac : 2 * 2^m - 24 = 2^5 * (2^(m - 4) - 1) + 8 := by rw [hpowN]; norm_num; omega
  rw [hfac, KnightPascal.row_block (n := 5) (b := 8) (by decide : 8 < 2^5) (2^(m - 4) - 1) y]
  simp only [KnightPascal.row_full (m - 4), show (8 : ℕ) = 2^3 by decide, KnightPascal.row_pow 3]
  norm_num
  rw [hpowZ]
  constructor
  · rintro ⟨Z, ⟨hz1, hz2, hzpar⟩, h8 | h8⟩ <;> omega
  · rintro ⟨hy1, hy2, h24 | h40⟩
    · refine ⟨(y + 8) / 32, ⟨by omega, by omega, by omega⟩, Or.inr (by omega)⟩
    · refine ⟨(y - 8) / 32, ⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩

def c1RowBool (s z : ℤ) (j : ℕ) : Bool :=
  let yj := z + 16 * (j : ℤ)
  decide (-(2 * s - 24) ≤ yj ∧ yj ≤ 2 * s - 24 ∧ (yj % 64 = 24 ∨ yj % 64 = 40))

lemma c1_seed_ok {m : ℕ} (hm : 5 ≤ m) (Y : ℤ)
    (hYlo : -3 ≤ Y) (hYhi : Y ≤ 2 * (2 : ℤ)^m - 1) :
    let s := (2 : ℤ)^m
    let q := (Y - 32) / 16
    let z := 16 * q + 8
    let msk := KnightStrip.pack (c1RowBool s z) 5
    Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87) ∧
      (msk ∈ ([6, 19, 25, 12, 3] : List ℕ)) ∧
      (msk = 3 → q = (2 * s - 48) / 16) := by
  intro s q z msk
  have hs_split : 2 * s = 64 * (2 : ℤ)^(m - 5) := by
    dsimp only [s]
    calc 2 * (2 : ℤ)^m = 2 * (2 : ℤ)^((m - 5) + 5) := by rw [Nat.sub_add_cancel hm]
      _ = 64 * (2 : ℤ)^(m - 5) := by rw [pow_add]; ring
  have hK1 : 1 ≤ (2 : ℤ)^(m - 5) := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  set K := (2 : ℤ)^(m - 5)
  have hseed : Seed (2 * 2^m - 24) (KnightStrip.spread msk 5) (16 * q - 56) (16 * q - 7) (16 * q + 87) := by
    refine ⟨by omega, fun y hlo hhi => ?_⟩
    rw [KnightStrip.spread_ok, row_two_pow_sub_24 hm]
    simp only [msk, KnightStrip.pack_ok, c1RowBool, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, ⟨_, hb1, hb2, hb3⟩, hidx⟩
      have hy_eq : y = z + 16 * (j : ℤ) := by dsimp only [z] at *; omega
      rw [hy_eq]; exact ⟨hb1, hb2, hb3⟩
    · rintro ⟨hb1, hb2, hb3⟩
      let j : ℕ := ((y - z) / 16).toNat
      have hj_lt : j < 5 := by dsimp only [j, z] at *; omega
      have hy_eq : y = z + 16 * (j : ℤ) := by dsimp only [j, z] at *; omega
      refine ⟨j, hj_lt, ⟨hj_lt, by rwa [← hy_eq], by rwa [← hy_eq], by rwa [← hy_eq]⟩, ?_⟩
      dsimp only [z] at hy_eq ⊢; omega
  have hq_bounds : -3 ≤ q ∧ q ≤ 4 * K - 3 := by dsimp only [q] at *; omega
  by_cases htop : q = 4 * K - 3
  · have hf0 : c1RowBool s z 0 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
    have hf1 : c1RowBool s z 1 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
    have hf2 : c1RowBool s z 2 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
    have hf3 : c1RowBool s z 3 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
    have hf4 : c1RowBool s z 4 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
    have hmsk3 : msk = 3 := by
      dsimp only [msk]
      simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]
      decide
    refine ⟨hseed, by rw [hmsk3]; decide, fun _ => by omega⟩
  · have hq_le4 : q ≤ 4 * K - 4 := by omega
    rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with h0 | h1 | h2 | h3
    · have hf0 : c1RowBool s z 0 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hm_eq : msk = 6 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩
    · have hf0 : c1RowBool s z 0 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hm_eq : msk = 19 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩
    · have hf0 : c1RowBool s z 0 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hm_eq : msk = 25 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩
    · have hf0 : c1RowBool s z 0 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf1 : c1RowBool s z 1 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hf2 : c1RowBool s z 2 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf3 : c1RowBool s z 3 = true := by unfold c1RowBool; apply decide_eq_true; dsimp only [z]; omega
      have hf4 : c1RowBool s z 4 = false := by unfold c1RowBool; apply decide_eq_false; dsimp only [z]; omega
      have hm_eq : msk = 12 := by dsimp only [msk]; simp only [KnightStrip.pack, hf0, hf1, hf2, hf3, hf4]; decide
      exact ⟨hseed, by rw [hm_eq]; decide, by rw [hm_eq]; intro h; omega⟩

lemma c1Bit_mod16 (kp d : ℕ) (Y1 Y2 : ℤ) (h : Y1 % 16 = Y2 % 16) :
    c1Bit kp d Y1 = c1Bit kp d Y2 := by
  unfold c1Bit
  rw [h]

lemma c1_strip_even_ok {m : ℕ} (hm : 5 ≤ m) (kp d : ℕ) (hkp : kp ≤ 6) (hd : d ≤ 7) (Y : ℤ)
    (hYlo : -3 ≤ Y)
    (hYhi : Y ≤ 2 * (2 : ℤ)^m - 17 ∨
      (3 ≤ kp ∧ ((2 * ((kp : ℤ) - 3) - (d : ℤ)) = -2 ∨ (2 * ((kp : ℤ) - 3) - (d : ℤ)) = -1) ∧
       Y ≤ 2 * (2 : ℤ)^m + (2 * ((kp : ℤ) - 3) - (d : ℤ)) - 3 * ((kp : ℤ) - 3)))
    (hpar : ((2 * ((kp : ℤ) - 3) - (d : ℤ)) + Y - ((kp : ℤ) - 3)) % 2 = 0) :
    let s := (2 : ℤ)^m
    let dy : ℤ := 2 * ((kp : ℤ) - 3) - (d : ℤ)
    ((4 * s + dy, Y) ∈ gen (2 * 2^m - 3 + kp)) ↔ c1Bit kp d Y = true := by
  intro s dy
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
  have hY_ub : Y ≤ 2 * s - 1 := by dsimp only [s, dy] at hYhi ⊢; omega
  obtain ⟨hseed, hmem_msk, hmsk3⟩ := c1_seed_ok hm Y hYlo hY_ub
  set q := (Y - 32) / 16
  set msk := KnightStrip.pack (c1RowBool s (16 * q + 8)) 5
  have ha8 : 8 ∣ (2 * 2^m - 24) := by
    have : 8 ∣ 2 * 2^m := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 3 ≤ m)) 2
    omega
  have hready : KnightStrip.Ready 1 (2 * 2^m - 24) false := KnightStrip.ready (Or.inl rfl) ha8
  have htime : (2 * 2^m - 24) + (21 + kp) = 2 * 2^m - 3 + kp := by omega
  have hwidth : d ≤ KnightStrip.width false (21 + kp) := by
    unfold KnightStrip.width; split_ifs <;> omega
  have hsite : KnightStrip.Site 1 ((2 * 2^m - 24) + (21 + kp)) d (4 * s + dy, Y) := by
    rw [htime]
    unfold KnightStrip.Site KnightStrip.L
    simp only [if_true]
    have htZ : ((2 * 2^m - 3 + kp : ℕ) : ℤ) = 2 * s - 3 + (kp : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), hcast2]; norm_num
    rw [htZ]
    dsimp only [dy]
    exact ⟨by omega, by omega⟩
  have hreach : KnightStrip.Reach 1 (21 + kp) d (4 * s + dy, Y) (16 * q - 7) (16 * q + 87) := by
    unfold KnightStrip.Reach KnightStrip.Y
    simp only [if_true]
    dsimp only [q]; omega
  have hm_all := KnightStrip.match_all (Or.inl rfl) hready hseed (21 + kp) hwidth hsite hreach
  rw [htime, ← (KnightStrip.runFast_eq (Or.inl rfl) false (KnightStrip.spread msk 5) (21 + kp))] at hm_all
  simp only [KnightStrip.Y, if_true] at hm_all
  let off : ℕ := (Y - 32 - 16 * q).toNat
  have hoff_lt : off < 16 := by dsimp only [off, q]; omega
  let rz : ℕ := 32 + off
  have hrzZ : (rz : ℤ) = Y - 16 * q := by dsimp only [rz, off, q]; omega
  have hidx_eq : (Y - (16 * q - 56)).toNat = 56 + rz := by omega
  rw [hidx_eq] at hm_all
  have hcm := checkC1Masks_ok
  unfold checkC1Masks at hcm
  simp only [Bool.and_eq_true] at hcm
  have hband_ok := List.all_eq_true.mp hcm.1.1.1 msk hmem_msk
  have hb1 := all_range_of hband_ok (by omega : kp < 7)
  have hb2 := all_range_of hb1 (by omega : d < 8)
  have hb3 := all_range_of hb2 hoff_lt
  have hpar_rz : ((2 * ((kp : ℤ) - 3) - (d : ℤ) + (rz : ℤ) - ((kp : ℤ) - 3)) % 2 != 0) = false := by
    have : (2 * ((kp : ℤ) - 3) - (d : ℤ) + (rz : ℤ) - ((kp : ℤ) - 3)) % 2 = 0 := by omega
    rw [this]; decide
  rw [if_neg (by rw [hpar_rz]; decide)] at hb3
  have hc1_eq : c1Bit kp d (rz : ℤ) = c1Bit kp d Y := c1Bit_mod16 kp d (rz : ℤ) Y (by omega)
  have hs16 : (2 * (2 : ℤ)^m) % 16 = 0 := by
    have : (2 : ℤ)^4 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
    norm_num at this; omega
  have hs_def : s = (2 : ℤ)^m := rfl
  by_cases hm3 : msk = 3
  · rw [show (msk == 3) = true by rw [hm3]; rfl, if_pos rfl] at hb3
    have hq_top := hmsk3 hm3
    rcases hYhi with hlow | ⟨hkp3, hdy12, hYbound⟩
    · exfalso; dsimp only [q] at hq_top; omega
    · have hcond3 : 0 ≤ (kp : ℤ) - 3 ∧ (dy = -2 ∨ dy = -1) ∧
          (rz : ℤ) ≤ 48 + dy - 3 * ((kp : ℤ) - 3) := by
        refine ⟨by omega, hdy12, ?_⟩
        dsimp only [q] at hq_top
        omega
      rw [if_pos (decide_eq_true hcond3), beq_iff_eq, hc1_eq] at hb3
      exact hm_all.symm.trans (by rw [hb3])
  · rw [if_neg (by simp [hm3]), beq_iff_eq, hc1_eq] at hb3
    exact hm_all.symm.trans (by rw [hb3])

lemma c1_strip_low_ok {m : ℕ} (hm : 5 ≤ m) (k d : ℕ) (hk : k < 6) (hd : d ≤ 7) (Y : ℤ)
    (hYlo : -3 ≤ Y) (hYhi : Y ≤ 2 * (2 : ℤ)^m - 17) :
    let s := (2 : ℤ)^m
    let kp := k + 1
    let dy : ℤ := 2 * ((kp : ℤ) - 3) - (d : ℤ)
    ((4 * s + dy, Y) ∈ gen (2 * 2^m - 2 + k)) ↔ c1Bit kp d Y = true := by
  intro s kp dy
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
  have htime : 2 * 2^m - 2 + k = 2 * 2^m - 3 + kp := by dsimp only [kp]; omega
  by_cases hpar : (dy + Y - ((kp : ℤ) - 3)) % 2 = 0
  · rw [htime]
    exact c1_strip_even_ok hm kp d (by dsimp only [kp]; omega) hd Y hYlo (Or.inl hYhi) hpar
  · have hcm := checkC1Masks_ok
    unfold checkC1Masks at hcm
    simp only [Bool.and_eq_true] at hcm
    have hw1 := all_range_of hcm.1.1.2 hk
    have hw2 := all_range_of hw1 (by omega : d < 8)
    let r : ℕ := (Y % 16).toNat
    have hr_lt : r < 16 := by dsimp only [r]; omega
    have hw3 := all_range_of hw2 hr_lt
    have hrZ : (r : ℤ) = Y % 16 := Int.toNat_of_nonneg (Int.emod_nonneg Y (by decide))
    have hpar_r : ((2 * (((k + 1 : ℕ) : ℤ) - 3) - (d : ℤ) + (r : ℤ) - (((k + 1 : ℕ) : ℤ) - 3)) % 2 == 0) = false := by
      dsimp only [kp, dy] at hpar
      have : (2 * (((k + 1 : ℕ) : ℤ) - 3) - (d : ℤ) + (r : ℤ) - (((k + 1 : ℕ) : ℤ) - 3)) % 2 ≠ 0 := by omega
      exact beq_eq_false_iff_ne.mpr this
    rw [if_neg (by rw [hpar_r]; decide)] at hw3
    have hc_r1 : c1Bit kp d (r : ℤ) = c1Bit kp d Y := c1Bit_mod16 kp d (r : ℤ) Y (by omega)
    rw [show 2 * 2^m - 2 + k = (2 * 2^m - 3 + k) + 1 by omega,
        mem_succ_iff_of_wrong_par (by
          have htZ : (((2 * 2^m - 3 + k) + 1 : ℕ) : ℤ) = 2 * s - 2 + (k : ℤ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), hcast2]; ring
          rw [htZ]; dsimp only [kp, dy] at hpar ⊢; omega)]
    by_cases hd1 : d ≤ 1
    · rw [if_pos hd1, beq_iff_eq, hc_r1] at hw3
      rw [hw3]
      simp only [Bool.false_eq_true, iff_false]
      intro hmem
      have hext := (KnightBits.extent hmem).2.1
      have htZ : ((2 * 2^m - 3 + k : ℕ) : ℤ) = 2 * s - 3 + (k : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), hcast2]; ring
      rw [htZ] at hext; dsimp only [dy, kp] at hext; omega
    · rw [if_neg hd1, beq_iff_eq, hc_r1, show kp - 1 = k by dsimp only [kp]; omega] at hw3
      have hc_r2 : c1Bit k (d - 2) (r : ℤ) = c1Bit k (d - 2) Y := c1Bit_mod16 k (d - 2) (r : ℤ) Y (by omega)
      rw [hc_r2] at hw3
      rw [hw3]
      have hdy_prev : dy = 2 * ((k : ℤ) - 3) - ((d - 2 : ℕ) : ℤ) := by dsimp only [dy, kp]; omega
      rw [hdy_prev]
      exact c1_strip_even_ok hm k (d - 2) (by omega) (by omega) Y hYlo (Or.inl hYhi)
        (by dsimp only [dy, kp] at hpar hdy_prev; omega)

lemma corner_cell_sound {m : ℕ} (hm : 5 ≤ m) (k ix iy : ℕ)
    (hk : k < 6) (hix : ix < 26) (hiy : iy < 26)
    (hkn : cornerKnown k ix iy = true) :
    ((8 * (2 : ℤ)^m + ((ix : ℤ) - 11), 8 * (2 : ℤ)^m + ((iy : ℤ) - 11)) ∈ gen (6 * 2^m - 2 + k)) ↔
      cornerLive k ix iy = true := by
  set s := (2 : ℤ)^m
  have hs_def : s = (2 : ℤ)^m := rfl
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hca_all := checkCornerAll_ok
  unfold checkCornerAll at hca_all
  simp only [Bool.and_eq_true] at hca_all
  have hlive_kn : ∀ k' < 6, ∀ x' < 26, ∀ y' < 26,
      cornerLive k' x' y' = true → cornerKnown k' x' y' = true := by
    intro k' hk' x' hx' y' hy' hlv'
    have c1 := all_range_of (all_range_of (all_range_of hca_all.1 hk') hx') hy'
    cases hk_b : cornerKnown k' x' y'
    · rw [hlv', hk_b] at c1; simp at c1
    · rfl
  induction k using Nat.strong_induction_on generalizing ix iy with
  | h k ih =>
    have hcc := all_range_of (all_range_of (all_range_of hca_all.1 hk) hix) hiy
    rw [if_neg (by simp [hkn])] at hcc
    unfold checkCornerCell at hcc
    rw [if_neg (by rw [hkn]; decide)] at hcc
    dsimp only at hcc
    set dt : ℤ := (k : ℤ) - 2
    set dx : ℤ := (ix : ℤ) - 11
    set dy : ℤ := (iy : ℤ) - 11
    by_cases hdiag : dx = dy
    · rw [show (dx == dy) = true by rw [hdiag]; exact beq_self_eq_true _, if_pos rfl, beq_iff_eq] at hcc
      rw [hcc, hdiag]; simp only [Bool.false_eq_true, iff_false]
      exact diagonal_dark _ (8 * s + dy) (by dsimp only [dy]; omega)
    rw [show (dx == dy) = false by exact beq_eq_false_iff_ne.mpr hdiag, if_neg (by decide)] at hcc
    by_cases hup : (k < 2 ∧ 2 * dt < dx ∧ 2 * dt < dy)
    · rw [if_pos (decide_eq_true hup), beq_iff_eq] at hcc
      rw [hcc]; simp only [Bool.false_eq_true, iff_false]
      have ht_eq : 6 * 2^m - 2 + k = 2^(m + 2) + (2 * 2^m - 2 + k) := by rw [pow_succ, pow_succ]; omega
      have hpowZ4 : (2 : ℤ)^(m + 2) = 4 * s := by rw [hs_def, pow_succ, pow_succ]; ring
      have hwZ : ((2 * 2^m - 2 + k : ℕ) : ℤ) = 2 * s + dt := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; dsimp only [dt]; ring
      rw [ht_eq]
      exact upper_speed2 (k := m + 2) (by omega) (2 * 2^m - 2 + k) (8 * s + dx) (8 * s + dy)
        (by rw [hpowZ4]; left; dsimp only [dx, dy]; omega)
        (by rw [hpowZ4, hwZ]; omega) (by rw [hpowZ4, hwZ]; omega)
    rw [if_neg (by rw [decide_eq_true_eq]; exact hup)] at hcc
    by_cases hc1x : (2 * dt < dx ∧ 0 ≤ 2 * dt - dy ∧ 2 * dt - dy ≤ 7)
    · rw [if_pos (decide_eq_true hc1x), beq_iff_eq] at hcc
      rw [hcc]
      have hsh : (8 * s + dx, 8 * s + dy) = (8 * s + dx, 4 * s + (4 * s + dy)) :=
        Prod.ext rfl (by ring)
      have ht_eq : 6 * 2^m - 2 + k = 4 * 2^m + (2 * 2^m - 2 + k) := by omega
      have hU_Z : ((2 * 2^m - 2 + k : ℕ) : ℤ) = 2 * s + dt := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; dsimp only [dt]; ring
      rw [hsh, ht_eq, ← top8_copy hm (2 * 2^m - 2 + k) (by omega) dx (4 * s + dy)
        (by dsimp only [dy]; omega)
        (by rw [hU_Z]; omega) (by rw [hU_Z]; omega)
        (by dsimp only [dx, dy]; omega) (by rw [hU_Z]; omega)]
      rw [← gen_sw _ dx (4 * s + dy)]
      have hdy_eq : dy = 2 * (((k + 1 : ℕ) : ℤ) - 3) - (((2 * dt - dy).toNat : ℕ) : ℤ) := by
        dsimp only [dt] at hc1x ⊢; omega
      have hst := c1_strip_low_ok hm k (2 * dt - dy).toNat hk (by omega) dx
        (by dsimp only [dt] at hc1x; omega) (by dsimp only [dx]; omega)
      dsimp only at hst
      rwa [← hdy_eq] at hst
    rw [if_neg (by rw [decide_eq_true_eq]; exact hc1x)] at hcc
    by_cases hc1y : (2 * dt < dy ∧ 0 ≤ 2 * dt - dx ∧ 2 * dt - dx ≤ 7)
    · rw [if_pos (decide_eq_true hc1y), beq_iff_eq] at hcc
      rw [hcc, ← gen_sw _ (8 * s + dx) (8 * s + dy)]
      have hsh : (8 * s + dy, 8 * s + dx) = (8 * s + dy, 4 * s + (4 * s + dx)) :=
        Prod.ext rfl (by ring)
      have ht_eq : 6 * 2^m - 2 + k = 4 * 2^m + (2 * 2^m - 2 + k) := by omega
      have hU_Z : ((2 * 2^m - 2 + k : ℕ) : ℤ) = 2 * s + dt := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; dsimp only [dt]; ring
      rw [hsh, ht_eq, ← top8_copy hm (2 * 2^m - 2 + k) (by omega) dy (4 * s + dx)
        (by dsimp only [dx]; omega)
        (by rw [hU_Z]; omega) (by rw [hU_Z]; omega)
        (by dsimp only [dx, dy]; omega) (by rw [hU_Z]; omega)]
      rw [← gen_sw _ dy (4 * s + dx)]
      have hdx_eq : dx = 2 * (((k + 1 : ℕ) : ℤ) - 3) - (((2 * dt - dx).toNat : ℕ) : ℤ) := by
        dsimp only [dt] at hc1y ⊢; omega
      have hst := c1_strip_low_ok hm k (2 * dt - dx).toNat hk (by omega) dy
        (by dsimp only [dt] at hc1y; omega) (by dsimp only [dy]; omega)
      dsimp only at hst
      rwa [← hdx_eq] at hst
    rw [if_neg (by rw [decide_eq_true_eq]; exact hc1y)] at hcc
    have hded_guard : (decide (1 ≤ k ∧ 2 ≤ ix ∧ ix < 24 ∧ 2 ≤ iy ∧ iy < 24) && cornerKnown (k - 1) ix iy) = true := by
      cases hg : decide (1 ≤ k ∧ 2 ≤ ix ∧ ix < 24 ∧ 2 ≤ iy ∧ iy < 24) && cornerKnown (k - 1) ix iy
      · rw [if_neg (by rw [hg]; decide)] at hcc; exact Bool.noConfusion hcc
      · rfl
    rw [if_pos hded_guard] at hcc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hded_guard
    obtain ⟨⟨hk1, hix2, hix24, hiy2, hiy24⟩, hkn_prev⟩ := hded_guard
    have hprev_iff : ((8 * s + dx, 8 * s + dy) ∈ gen (6 * 2^m - 2 + (k - 1))) ↔
        cornerLive (k - 1) ix iy = true :=
      ih (k - 1) (by omega) ix iy (by omega) hix hiy hkn_prev
    have ht_succ : 6 * 2^m - 2 + k = (6 * 2^m - 2 + (k - 1)) + 1 := by omega
    by_cases hlv_prev : cornerLive (k - 1) ix iy = true
    · rw [if_pos hlv_prev, beq_iff_eq] at hcc
      exact iff_of_true (KnightBits.gen_le (by omega) (hprev_iff.mpr hlv_prev)) hcc
    rw [if_neg hlv_prev] at hcc
    simp only [Bool.not_eq_true] at hlv_prev
    have hold_dead : (8 * s + dx, 8 * s + dy) ∉ gen (6 * 2^m - 2 + (k - 1)) := by
      rw [hprev_iff, hlv_prev]; decide
    by_cases hpar_w : (dx + dy - dt) % 2 ≠ 0
    · rw [if_pos (decide_eq_true hpar_w), beq_iff_eq] at hcc
      rw [hcc, ht_succ, mem_succ_iff_of_wrong_par (by
        have htZ : (((6 * 2^m - 2 + (k - 1)) + 1 : ℕ) : ℤ) = 6 * s + dt := by
          rw [← ht_succ, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; dsimp only [dt]; ring
        rw [htZ]; omega)]
      exact iff_of_false hold_dead (by decide)
    rw [if_neg (by rw [decide_eq_true_eq]; exact hpar_w)] at hcc
    by_cases hlock2 : (decide (2 ≤ k) &&
        (cornerLive (k - 2) (ix + 1) (iy + 2) || cornerLive (k - 2) (ix + 2) (iy + 1) ||
         cornerLive (k - 2) (ix - 1) (iy + 2) || cornerLive (k - 2) (ix - 2) (iy + 1) ||
         cornerLive (k - 2) (ix + 1) (iy - 2) || cornerLive (k - 2) (ix + 2) (iy - 1) ||
         cornerLive (k - 2) (ix - 1) (iy - 2) || cornerLive (k - 2) (ix - 2) (iy - 1))) = true
    · rw [if_pos hlock2, beq_iff_eq] at hcc
      rw [hcc, ht_succ]; simp only [Bool.false_eq_true, iff_false]
      obtain ⟨hk2_b, hcases2_b⟩ := Bool.and_eq_true_iff.mp hlock2
      have hk2 : 2 ≤ k := of_decide_eq_true hk2_b
      have hcases2 := hcases2_b
      simp only [Bool.or_eq_true] at hcases2
      have hsub2 : 6 * 2^m - 2 + (k - 2) = (6 * 2^m - 2 + (k - 1)) - 1 := by omega
      have kill2 : ∀ (nx ny : ℕ) (ddx ddy : ℤ), nx < 26 → ny < 26 →
          (nx : ℤ) = (ix : ℤ) + ddx → (ny : ℤ) = (iy : ℤ) + ddy → (ddx, ddy) ∈ steps →
          cornerLive (k - 2) nx ny = true → (8 * s + dx, 8 * s + dy) ∉ gen ((6 * 2^m - 2 + (k - 1)) + 1) := by
        intro nx ny ddx ddy hnx hny hx_eq hy_eq hst hlv2
        have hkn2 := hlive_kn (k - 2) (by omega) nx hnx ny hny hlv2
        have hm2 := (ih (k - 2) (by omega) nx ny (by omega) hnx hny hkn2).mpr hlv2
        rw [hsub2] at hm2
        apply step_dead_of_prev_nb (by omega) hold_dead
          (qx := 8 * s + ((nx : ℤ) - 11)) (qy := 8 * s + ((ny : ℤ) - 11)) _ hm2
        rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
        refine ⟨(ddx, ddy), hst, ?_⟩
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add, dx, dy] <;> omega
      rcases hcases2 with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact kill2 (ix + 1) (iy + 2) 1 2 (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by decide) h
      · exact kill2 (ix + 2) (iy + 1) 2 1 (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by decide) h
      · exact kill2 (ix - 1) (iy + 2) (-1) 2 (by omega) (by omega) (by omega) (by push_cast; ring) (by decide) h
      · exact kill2 (ix - 2) (iy + 1) (-2) 1 (by omega) (by omega) (by omega) (by push_cast; ring) (by decide) h
      · exact kill2 (ix + 1) (iy - 2) 1 (-2) (by omega) (by omega) (by push_cast; ring) (by omega) (by decide) h
      · exact kill2 (ix + 2) (iy - 1) 2 (-1) (by omega) (by omega) (by push_cast; ring) (by omega) (by decide) h
      · exact kill2 (ix - 1) (iy - 2) (-1) (-2) (by omega) (by omega) (by omega) (by omega) (by decide) h
      · exact kill2 (ix - 2) (iy - 1) (-2) (-1) (by omega) (by omega) (by omega) (by omega) (by decide) h
    rw [if_neg hlock2] at hcc
    have hnb_imp : ∀ (nx ny : ℕ) (ddx ddy : ℤ), nx < 26 → ny < 26 →
        (nx : ℤ) = (ix : ℤ) + ddx → (ny : ℤ) = (iy : ℤ) + ddy →
        cornerLive (k - 1) nx ny = true →
        (8 * s + dx + ddx, 8 * s + dy + ddy) ∈ gen (6 * 2^m - 2 + (k - 1)) := by
      intro nx ny ddx ddy hnx hny hxe hye hlv1
      have hkn1 := hlive_kn (k - 1) (by omega) nx hnx ny hny hlv1
      have hm1 := (ih (k - 1) (by omega) nx ny (by omega) hnx hny hkn1).mpr hlv1
      convert hm1 using 1
      ext <;> dsimp only [dx, dy] <;> omega
    set cnt :=
      (cornerLive (k - 1) (ix + 1) (iy + 2)).toNat +
      (cornerLive (k - 1) (ix + 2) (iy + 1)).toNat +
      (cornerLive (k - 1) (ix - 1) (iy + 2)).toNat +
      (cornerLive (k - 1) (ix - 2) (iy + 1)).toNat +
      (cornerLive (k - 1) (ix + 1) (iy - 2)).toNat +
      (cornerLive (k - 1) (ix + 2) (iy - 1)).toNat +
      (cornerLive (k - 1) (ix - 1) (iy - 2)).toNat +
      (cornerLive (k - 1) (ix - 2) (iy - 1)).toNat
    by_cases hcnt2 : 2 ≤ cnt
    · rw [if_pos hcnt2, beq_iff_eq] at hcc
      rw [hcc, ht_succ]; simp only [Bool.false_eq_true, iff_false]
      exact step_dead_of_nb_ge2 hold_dead
        (hnb_imp (ix + 1) (iy + 2) 1 2 (by omega) (by omega) (by push_cast; ring) (by push_cast; ring))
        (hnb_imp (ix + 2) (iy + 1) 2 1 (by omega) (by omega) (by push_cast; ring) (by push_cast; ring))
        (hnb_imp (ix - 1) (iy + 2) (-1) 2 (by omega) (by omega) (by omega) (by push_cast; ring))
        (hnb_imp (ix - 2) (iy + 1) (-2) 1 (by omega) (by omega) (by omega) (by push_cast; ring))
        (hnb_imp (ix + 1) (iy - 2) 1 (-2) (by omega) (by omega) (by push_cast; ring) (by omega))
        (hnb_imp (ix + 2) (iy - 1) 2 (-1) (by omega) (by omega) (by push_cast; ring) (by omega))
        (hnb_imp (ix - 1) (iy - 2) (-1) (-2) (by omega) (by omega) (by omega) (by omega))
        (hnb_imp (ix - 2) (iy - 1) (-2) (-1) (by omega) (by omega) (by omega) (by omega))
        hcnt2
    rw [if_neg hcnt2] at hcc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, hlv_eq⟩ := hcc
    have hnb_iff : ∀ (nx ny : ℕ) (ddx ddy : ℤ), nx < 26 → ny < 26 →
        (nx : ℤ) = (ix : ℤ) + ddx → (ny : ℤ) = (iy : ℤ) + ddy →
        cornerKnown (k - 1) nx ny = true →
        (((8 * s + dx + ddx, 8 * s + dy + ddy) ∈ gen (6 * 2^m - 2 + (k - 1))) ↔
          cornerLive (k - 1) nx ny = true) := by
      intro nx ny ddx ddy hnx hny hxe hye hkn1
      have hm1 := ih (k - 1) (by omega) nx ny (by omega) hnx hny hkn1
      convert hm1 using 2
      ext <;> dsimp only [dx, dy] <;> omega
    rw [hlv_eq, ht_succ]
    have hstep_eq := step_iff_of_nb_eq hold_dead
      (hnb_iff (ix + 1) (iy + 2) 1 2 (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) k0)
      (hnb_iff (ix + 2) (iy + 1) 2 1 (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) k1)
      (hnb_iff (ix - 1) (iy + 2) (-1) 2 (by omega) (by omega) (by omega) (by push_cast; ring) k2)
      (hnb_iff (ix - 2) (iy + 1) (-2) 1 (by omega) (by omega) (by omega) (by push_cast; ring) k3)
      (hnb_iff (ix + 1) (iy - 2) 1 (-2) (by omega) (by omega) (by push_cast; ring) (by omega) k4)
      (hnb_iff (ix + 2) (iy - 1) 2 (-1) (by omega) (by omega) (by push_cast; ring) (by omega) k5)
      (hnb_iff (ix - 1) (iy - 2) (-1) (-2) (by omega) (by omega) (by omega) (by omega) k6)
      (hnb_iff (ix - 2) (iy - 1) (-2) (-1) (by omega) (by omega) (by omega) (by omega) k7)
    exact hstep_eq

private lemma c1Bit_target_formula (u : ℕ) (b Y : ℤ)
    (hb : b = -2 ∨ b = -1) (hcase : u < 3 ∨ (u = 3 ∧ b = -1)) :
    c1Bit (u + 3) (2 * (u : ℤ) - b).toNat Y = decide (b = -2 ∧ Y % 2 ≠ 0) := by
  have hcm := checkC1Masks_ok
  unfold checkC1Masks at hcm
  simp only [Bool.and_eq_true] at hcm
  let r : ℕ := (Y % 16).toNat
  have hr_lt : r < 16 := by dsimp only [r]; omega
  have hrZ : (r : ℤ) = Y % 16 := Int.toNat_of_nonneg (Int.emod_nonneg Y (by decide))
  rw [← c1Bit_mod16 (u + 3) (2 * (u : ℤ) - b).toNat (r : ℤ) Y (by omega)]
  rcases hcase with hu3 | ⟨rfl, rfl⟩
  · have ht := all_range_of (all_range_of hcm.1.2 hu3) hr_lt
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    rcases hb with rfl | rfl
    · rw [show (2 * (u : ℤ) - (-2)).toNat = 2 * u + 2 by omega, ht.1]
      apply decide_eq_decide.mpr; omega
    · rw [show (2 * (u : ℤ) - (-1)).toNat = 2 * u + 1 by omega, ht.2]
      symm; apply decide_eq_false; omega
  · have ht := all_range_of hcm.2 hr_lt
    rw [beq_iff_eq] at ht
    rw [show (2 * ((3 : ℕ) : ℤ) - (-1)).toNat = 7 by decide, ht]
    symm; apply decide_eq_false; omega

private lemma c1_neg_b_strip_sub {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (b Y : ℤ)
    (hb : b = -2 ∨ b = -1) (hcase : u < 3 ∨ (u = 3 ∧ b = -1))
    (hYlo : -3 ≤ Y) (hYhi : Y ≤ 2 * (2 : ℤ)^m + b - 3 * (u : ℤ)) :
    ((4 * (2 : ℤ)^m + b, Y) ∈ gen (2 * 2^m + u)) ↔ (b = -2 ∧ Y % 2 ≠ 0) := by
  set s := (2 : ℤ)^m
  have hs_def : s = (2 : ℤ)^m := rfl
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
  let d : ℕ := (2 * (u : ℤ) - b).toNat
  have hd7 : d ≤ 7 := by dsimp only [d]; rcases hcase with h | ⟨rfl, rfl⟩ <;> omega
  have hdy_eq : 2 * (((u + 3 : ℕ) : ℤ) - 3) - (d : ℤ) = b := by dsimp only [d]; omega
  by_cases hpar : (b + Y - (u : ℤ)) % 2 = 0
  · have hst := c1_strip_even_ok hm (u + 3) d (by rcases hcase with h | ⟨rfl, _⟩ <;> omega) hd7 Y hYlo
      (Or.inr ⟨by omega, by rwa [hdy_eq], by rw [hdy_eq]; push_cast; linarith⟩)
      (by rw [hdy_eq]; push_cast; convert hpar using 2; ring)
    dsimp only at hst
    rw [hdy_eq, show 2 * 2^m - 3 + (u + 3) = 2 * 2^m + u by omega,
        c1Bit_target_formula u b Y hb hcase, decide_eq_true_eq] at hst
    exact hst
  · cases u with
    | zero =>
      rw [Nat.add_zero, show 2 * 2^m = (2 * 2^m - 1) + 1 by omega,
          mem_succ_iff_of_wrong_par (by
            have : (((2 * 2^m - 1) + 1 : ℕ) : ℤ) = 2 * s := by rw [show (2 * 2^m - 1) + 1 = 2 * 2^m by omega, hcast2]
            rw [this]; omega)]
      rcases hb with rfl | rfl
      · have hYodd : Y % 2 ≠ 0 := by omega
        refine iff_of_true ?_ ⟨rfl, hYodd⟩
        have hpow1 : 2 * 2^m = 2^(m + 1) := by rw [pow_succ]; ring
        have hpow1Z : (2 : ℤ)^(m + 1) = 2 * s := by rw [hs_def, pow_succ]; ring
        have hert : 4 * s + (-2) = 2 * ((2 * 2^m - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega), hcast2]; ring
        rw [KnightPascal.vertical (t := 2 * 2^m - 1) (p := (4 * s + (-2), Y)) hert,
            hpow1, KnightPascal.row_full (m + 1), hpow1Z]
        dsimp only
        omega
      · simp only [show (-1 : ℤ) = -2 ↔ False by decide, false_and, iff_false]
        intro hmem
        have hext := (KnightBits.extent hmem).2.1
        rw [Nat.cast_sub (by omega), hcast2] at hext
        dsimp only at hext; omega
    | succ v =>
      rw [show 2 * 2^m + (v + 1) = (2 * 2^m + v) + 1 by omega,
          mem_succ_iff_of_wrong_par (by
            push_cast [hcast2]; omega)]
      let dv : ℕ := (2 * (v : ℤ) - b).toNat
      have hdv7 : dv ≤ 7 := by dsimp only [dv]; rcases hcase with h | ⟨h, _⟩ <;> omega
      have hdy_v : 2 * (((v + 3 : ℕ) : ℤ) - 3) - (dv : ℤ) = b := by dsimp only [dv]; omega
      have hv_lt3 : v < 3 := by rcases hcase with h | ⟨h, _⟩ <;> omega
      have hst := c1_strip_even_ok hm (v + 3) dv (by omega) hdv7 Y hYlo
        (Or.inr ⟨by omega, by rwa [hdy_v], by rw [hdy_v]; push_cast at hYhi ⊢; omega⟩)
        (by rw [hdy_v]; push_cast at hpar ⊢; omega)
      dsimp only at hst
      rw [hdy_v, show 2 * 2^m - 3 + (v + 3) = 2 * 2^m + v by omega,
          c1Bit_target_formula v b Y hb (Or.inl hv_lt3), decide_eq_true_eq] at hst
      exact hst

theorem neg_b_6s {m : ℕ} (hm : 5 ≤ m) {u : ℕ} (hu : u ≤ 3) (a b : ℤ)
    (hb : b = -2 ∨ b = -1) (hlo : 3 * (u : ℤ) ≤ b - a) (hhi : b - a < 2 * (2 : ℤ)^m) :
    ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u)) ↔
      (b = -2 ∧ a % 2 ≠ 0) := by
  set s := (2 : ℤ)^m
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have h64N : 64 ≤ 2 * 2^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega
  have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
  have hs_even : (2 * s) % 2 = 0 := by omega
  set x0 : ℤ := 2 * s + a
  by_cases hcorner : x0 ≤ 6
  · have hx0_lo : -1 ≤ x0 := by dsimp only [x0]; omega
    let off : ℕ := (x0 + 1).toNat
    have hoff8 : off < 8 := by dsimp only [off]; omega
    have hca_all := checkCornerAll_ok
    unfold checkCornerAll at hca_all
    simp only [Bool.and_eq_true] at hca_all
    have hcu := all_range_of (all_range_of hca_all.2 (by omega : u < 4)) hoff8
    have hoffZ : ((off : ℤ) - 1) = x0 := by dsimp only [off]; omega
    rw [hoffZ] at hcu
    have ht_eq : 6 * 2^m + u = 6 * 2^m - 2 + (u + 2) := by omega
    have hix_lt : (x0 + 11).toNat < 26 := by omega
    have hx_pt : 8 * s + (((x0 + 11).toNat : ℤ) - 11) = 10 * s + a := by dsimp only [x0]; omega
    rcases hb with rfl | rfl
    · rw [if_pos (by dsimp only [x0]; omega : -2 < x0)] at hcu
      simp only [Bool.and_eq_true, beq_iff_eq] at hcu
      have hcs := corner_cell_sound hm (u + 2) (x0 + 11).toNat 9 (by omega) hix_lt (by decide) hcu.1.1
      rw [hx_pt, show 8 * s + (((9 : ℕ) : ℤ) - 11) = 8 * s + (-2) by ring, ← ht_eq, hcu.1.2,
          decide_eq_true_eq] at hcs
      rw [hcs]
      dsimp only [x0]; omega
    · rw [if_pos (by dsimp only [x0]; omega : -1 < x0)] at hcu
      simp only [Bool.and_eq_true, beq_iff_eq] at hcu
      have hcs := corner_cell_sound hm (u + 2) (x0 + 11).toNat 10 (by omega) hix_lt (by decide) hcu.2.1
      rw [hx_pt, show 8 * s + (((10 : ℕ) : ℤ) - 11) = 8 * s + (-1) by ring, ← ht_eq, hcu.2.2] at hcs
      rw [hcs]
      simp
  · have hx0_7 : 7 ≤ x0 := by omega
    have hsh : (10 * s + a, 8 * s + b) = (8 * s + x0, 4 * s + (4 * s + b)) :=
      Prod.ext (by dsimp only [x0]; ring) (by ring)
    have ht_eq : 6 * 2^m + u = 4 * 2^m + (2 * 2^m + u) := by omega
    have hU_Z : ((2 * 2^m + u : ℕ) : ℤ) = 2 * s + (u : ℤ) := by push_cast; rfl
    rw [hsh, ht_eq, ← top8_copy hm (2 * 2^m + u) (by omega) x0 (4 * s + b)
      (by omega) (by rw [hU_Z]; omega) (by rw [hU_Z]; omega)
      (by omega) (by rw [hU_Z]; omega)]
    rw [← gen_sw _ x0 (4 * s + b)]
    have hx0_par : (x0 % 2 ≠ 0) ↔ (a % 2 ≠ 0) := by dsimp only [x0]; omega
    rw [← hx0_par]
    by_cases hcase : u < 3 ∨ (u = 3 ∧ b = -1)
    · exact c1_neg_b_strip_sub hm u b x0 hb hcase (by omega) (by dsimp only [x0]; omega)
    · have hu3 : u = 3 ∧ b = -2 := by omega
      rcases hu3 with ⟨rfl, rfl⟩
      have hu2 := c1_neg_b_strip_sub hm 2 (-2) x0 (Or.inl rfl) (Or.inl (by decide))
        (by omega) (by dsimp only [x0] at *; omega)
      by_cases hodd : x0 % 2 ≠ 0
      · have hmem2 : (4 * s + (-2), x0) ∈ gen (2 * 2^m + 2) := hu2.mpr ⟨rfl, hodd⟩
        exact iff_of_true (KnightBits.gen_le (by omega) hmem2) ⟨rfl, hodd⟩
      · rw [show 2 * 2^m + 3 = (2 * 2^m + 2) + 1 by omega,
            mem_succ_iff_of_wrong_par (by push_cast [hcast2]; omega), hu2]



/-! ## Section 5: `gKnown_6s`, `gSettledEq_sound`, `d2_empty_6s_top8`, and `tbl1_sound_6s` -/

lemma gKnown_6s {m : ℕ} (hm : 5 ≤ m) {u : ℕ} {a b : ℤ}
    (hk : gKnown grid6List u a b = true) :
    ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u)) ↔
      gLive grid6List u a b = true := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  exact gKnown_6s_of hm (fun u0 hu0 a0 b0 hb0 hlo0 hhi0 =>
    neg_b_6s hm hu0 a0 b0 hb0 hlo0 (by omega)) hk

lemma gLockedAt_6s {m : ℕ} (hm : 5 ≤ m) {tau : ℕ} {a b : ℤ}
    (hlk : gLockedAt grid6List tau a b = true) :
    KnightSettle.Locked (6 * 2^m + tau) (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  exact gLockedAt_6s_of hm (fun u0 hu0 a0 b0 hb0 hlo0 hhi0 =>
    neg_b_6s hm hu0 a0 b0 hb0 hlo0 (by omega)) hlk

lemma gSettledEq_iff (g2 g6 : List (ℕ × ℕ)) (a b : ℤ) :
    gSettledEq g2 g6 a b =
      ((List.range 20).any fun k =>
        let tau := k + 1
        (List.range (tau + 1)).all (fun i =>
          gKnown g2 i a b && gKnown g6 i a b && (gLive g2 i a b == gLive g6 i a b)) &&
        gLockedAt g2 tau a b && gLockedAt g6 tau a b) := rfl

lemma gSettledEq_decomp {g2 g6 : List (ℕ × ℕ)} {a b : ℤ}
    (hs : gSettledEq g2 g6 a b = true) :
    ∃ k < 20,
      let tau := k + 1
      (∀ i ≤ tau, gKnown g2 i a b = true ∧ gKnown g6 i a b = true ∧
        gLive g2 i a b = gLive g6 i a b) ∧
      gLockedAt g2 tau a b = true ∧ gLockedAt g6 tau a b = true := by
  rw [gSettledEq_iff] at hs
  obtain ⟨k, hk20, htau_ok⟩ := any_range_of hs
  dsimp only at htau_ok
  simp only [Bool.and_eq_true] at htau_ok
  obtain ⟨⟨hall, hlk2⟩, hlk6⟩ := htau_ok
  refine ⟨k, hk20, fun i hi => ?_, hlk2, hlk6⟩
  have hi_ok := all_range_of hall (by omega : i < k + 1 + 1)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi_ok
  exact ⟨hi_ok.1.1, hi_ok.1.2, hi_ok.2⟩

lemma gSettledEq_sound {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (a b : ℤ)
    (hs : gSettledEq grid2List grid6List a b = true) :
    ((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + u)) ↔
      ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + u)) := by
  obtain ⟨k, _, hall, hlk2, hlk6⟩ := gSettledEq_decomp hs
  set tau := k + 1
  have hmatch : ∀ i ≤ tau,
      (((4 * (2 : ℤ)^m + a, 2 * (2 : ℤ)^m + b) ∈ gen (2 * 2^m + i)) ↔
        ((10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∈ gen (6 * 2^m + i))) := by
    intro i hi
    obtain ⟨hk2, hk6, heq⟩ := hall i hi
    have h2 := gKnown_2s hm hk2
    rw [heq] at h2
    exact h2.trans (gKnown_6s hm hk6).symm
  by_cases hle : u ≤ tau
  · exact hmatch u hle
  · rw [KnightSettle.stable (by omega : 0 < 2 * 2^m + tau) (by omega) (gLockedAt_2s hm hlk2),
        KnightSettle.stable (by omega : 0 < 6 * 2^m + tau) (by omega) (gLockedAt_6s hm hlk6)]
    exact hmatch tau le_rfl

theorem d2_empty_6s_top8 {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (a b : ℤ)
    (hb0 : 0 ≤ b) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hlo : 3 * (u : ℤ) < b - a) (hhi : b - a < 2 * (2 : ℤ)^m) :
    (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + b) ∉ gen (6 * 2^m + u) := by
  set s := (2 : ℤ)^m
  have hs_def : s = (2 : ℤ)^m := rfl
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u generalizing a b with
  | zero =>
    by_cases hb_pos : 0 < b
    · exact upper_6s (by omega : 4 ≤ m) 0 a b (by omega) (by omega) (by omega)
    · have hb_eq : b = 0 := by omega
      subst hb_eq
      simp only [add_zero]
      exact zero_6s_top_dead (by omega : 4 ≤ m) a (by omega) (by omega)
  | succ v ih =>
    by_cases hgt : 2 * ((v + 1 : ℕ) : ℤ) < b
    · exact upper_6s (by omega : 4 ≤ m) (v + 1) a b (by omega) hgt (by omega)
    by_cases heq2 : b = 2 * ((v + 1 : ℕ) : ℤ)
    · rw [heq2]
      exact row_b2u_neg_6s (by omega : 4 ≤ m) (v + 1) a
        (by push_cast at hlo heq2 ⊢; omega) (by omega)
    have hbv : b ≤ 2 * (v : ℤ) + 1 := by push_cast at hgt heq2; omega
    have hold : (10 * s + a, 8 * s + b) ∉ gen (6 * 2^m + v) :=
      ih a b hb0 (by push_cast at hmv8; omega) (by push_cast at hlo; omega) hhi
    have kill_nb_ge0 : ∀ aq bq : ℤ,
        a - 2 ≤ aq → aq ≤ a + 2 → b - 2 ≤ bq → bq ≤ b + 2 →
        0 ≤ bq → 2 * (v : ℤ) - bq ≤ 8 → 3 * (v : ℤ) < bq - aq →
        (10 * s + aq, 8 * s + bq) ∉ gen (6 * 2^m + v) := by
      intro aq bq ha1 ha2 hb1 hb2 hbq0 hmvq hloq
      by_cases hlt2s : bq - aq < 2 * s
      · exact ih aq bq hbq0 hmvq hloq hlt2s
      by_cases heq2s : bq - aq = 2 * s
      · have hdiag : 10 * s + aq = 8 * s + bq := by omega
        rw [hdiag]
        exact diagonal_dark _ (8 * s + bq) (by omega)
      · let aq' := bq - 2 * s
        let bq' := aq + 2 * s
        rw [← gen_sw _ (10 * s + aq) (8 * s + bq),
            show (8 * s + bq, 10 * s + aq) = (10 * s + aq', 8 * s + bq') by
              ext <;> dsimp only [aq', bq'] <;> ring]
        by_cases hbq0' : 0 ≤ bq'
        · exact ih aq' bq' hbq0'
            (by dsimp only [bq']; push_cast at hmv8; omega)
            (by dsimp only [aq', bq']; push_cast at hlo; omega)
            (by dsimp only [aq', bq']; omega)
        · have hbq_m1 : bq' = -1 := by dsimp only [bq']; omega
          have hv3 : v ≤ 3 := by dsimp only [bq'] at hbq_m1; push_cast at hmv8; omega
          rw [neg_b_6s hm hv3 aq' bq' (Or.inr hbq_m1)
            (by dsimp only [aq', bq']; push_cast at hlo; omega)
            (by dsimp only [aq', bq']; omega)]
          rw [hbq_m1]; simp
    rw [show 6 * 2^m + (v + 1) = (6 * 2^m + v) + 1 by omega]
    by_cases hb1 : 1 ≤ b
    · rw [KnightBits.birth_iff]
      rintro (h1 | hcard)
      · exact hold h1
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
        obtain ⟨hqn, hqg⟩ := Finset.mem_filter.mp hq
        have hstep := (mem_nbrs' q (10 * s + a, 8 * s + b)).mp hqn
        dsimp only at hstep
        let aq := q.1 - 10 * s
        let bq := q.2 - 8 * s
        have hq_eq : (10 * s + aq, 8 * s + bq) = q :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
        rw [← hq_eq] at hqg
        clear hcard hq hqn hq_eq
        have hbounds_q : a - 2 ≤ aq ∧ aq ≤ a + 2 ∧ b - 2 ≤ bq ∧ bq ≤ b + 2 ∧
            2 * (v : ℤ) - bq ≤ 8 ∧ 3 * (v : ℤ) < bq - aq := by
          clear hold kill_nb_ge0 hqg
          dsimp only [aq, bq]
          push_cast at hmv8 hlo
          rcases hstep with h|h|h|h|h|h|h|h <;> omega
        by_cases hbq0 : 0 ≤ bq
        · exact kill_nb_ge0 aq bq hbounds_q.1 hbounds_q.2.1 hbounds_q.2.2.1 hbounds_q.2.2.2.1
            hbq0 hbounds_q.2.2.2.2.1 hbounds_q.2.2.2.2.2 hqg
        · have hbq_m1 : bq = -1 ∧ b = 1 := by
            clear hold kill_nb_ge0 hqg
            dsimp only [bq] at hbq0 ⊢; rcases hstep with h|h|h|h|h|h|h|h <;> omega
          have hv3 : v ≤ 3 := by push_cast at hmv8; omega
          have hneg := (neg_b_6s hm hv3 aq bq (Or.inr hbq_m1.1)
            (by omega) (by omega)).mp hqg
          omega
    · have hb_zero : b = 0 := by omega
      subst hb_zero
      have hv3 : v ≤ 3 := by push_cast at hmv8; omega
      let q1 : Cell := (10 * s + (a + 1), 8 * s + (-2))
      let q2 : Cell := (10 * s + (a - 1), 8 * s + (-2))
      have hq1_n : q1 ∈ nbrs (10 * s + a, 8 * s + 0) := by
        rw [mem_nbrs']; dsimp only [q1]; omega
      have hq2_n : q2 ∈ nbrs (10 * s + a, 8 * s + 0) := by
        rw [mem_nbrs']; dsimp only [q2]; omega
      have hne : q1 ≠ q2 := by
        intro he; have := congrArg Prod.fst he; dsimp only [q1, q2] at this; omega
      have honly : ∀ q ∈ nbrs (10 * s + a, 8 * s + 0), q ∈ gen (6 * 2^m + v) → q = q1 ∨ q = q2 := by
        rintro ⟨qx, qy⟩ hqn hqg
        have hstep := (mem_nbrs' (qx, qy) (10 * s + a, 8 * s + 0)).mp hqn
        clear hqn
        dsimp only at hstep
        let aq := qx - 10 * s
        let bq := qy - 8 * s
        have hq_eq : (10 * s + aq, 8 * s + bq) = (qx, qy) :=
          Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso; exact kill_nb_ge0 aq bq (by dsimp only [aq]; omega) (by dsimp only [aq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [bq]; omega) (by dsimp only [bq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [aq, bq]; push_cast at hlo; omega) (hq_eq.symm ▸ hqg)
        · exfalso; exact kill_nb_ge0 aq bq (by dsimp only [aq]; omega) (by dsimp only [aq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [bq]; omega) (by dsimp only [bq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [aq, bq]; push_cast at hlo; omega) (hq_eq.symm ▸ hqg)
        · exfalso; exact kill_nb_ge0 aq bq (by dsimp only [aq]; omega) (by dsimp only [aq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [bq]; omega) (by dsimp only [bq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [aq, bq]; push_cast at hlo; omega) (hq_eq.symm ▸ hqg)
        · exfalso; exact kill_nb_ge0 aq bq (by dsimp only [aq]; omega) (by dsimp only [aq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [bq]; omega) (by dsimp only [bq]; omega)
            (by dsimp only [bq]; omega) (by dsimp only [aq, bq]; push_cast at hlo; omega) (hq_eq.symm ▸ hqg)
        · left; exact Prod.ext (by dsimp only [q1]; omega) (by dsimp only [q1]; omega)
        · exfalso
          have hbq1 : bq = -1 := by dsimp only [bq]; omega
          have hneg := (neg_b_6s hm hv3 aq bq (Or.inr hbq1)
            (by dsimp only [aq, bq]; push_cast at hlo; omega)
            (by dsimp only [aq, bq]; omega)).mp (hq_eq.symm ▸ hqg)
          omega
        · right; exact Prod.ext (by dsimp only [q2]; omega) (by dsimp only [q2]; omega)
        · exfalso
          have hbq1 : bq = -1 := by dsimp only [bq]; omega
          by_cases hlt2s : bq - aq < 2 * s
          · have hneg := (neg_b_6s hm hv3 aq bq (Or.inr hbq1)
              (by dsimp only [aq, bq]; push_cast at hlo; omega) hlt2s).mp (hq_eq.symm ▸ hqg)
            omega
          · have heq_d : qx = qy := by dsimp only [aq, bq] at hlt2s; omega
            exact diagonal_dark _ qy (by omega) (heq_d ▸ hqg)
      rw [KnightSectorAnalytic.two_slots hold hq1_n hq2_n hne honly]
      intro hiff_not
      apply hiff_not
      dsimp only [q1, q2]
      rw [neg_b_6s hm hv3 (a + 1) (-2) (Or.inl rfl) (by push_cast at hlo; omega) (by omega),
          neg_b_6s hm hv3 (a - 1) (-2) (Or.inl rfl) (by push_cast at hlo; omega) (by omega)]
      omega

private lemma extract_miss6 (l6 gn6 : ℕ) (hok : checkMiss6N l6 gn6 = true)
    {mv : ℕ} {d : ℤ} {b : ℕ}
    (hmv1 : 1 ≤ mv) (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev1 : ((mv : ℤ) - d) % 2 = 0) (hb2 : b < 2) (hev2 : (b + mv) % 2 = 0) :
    let u := (b + mv) / 2
    let a := (-(b : ℤ) - d) / 2
    gnKnown l6 gn6 u a (b : ℤ) = true ∧
      gnLive l6 gn6 u a (b : ℤ) = tbl1Bit 11 (u % 16) d mv := by
  unfold checkMiss6N at hok
  have h1 := all_range_of hok (i := mv - 1) (by omega)
  simp only [show mv - 1 + 1 = mv by omega] at h1
  have h2 := all_range_of h1 (i := (d - dLo mv).toNat) (by omega)
  simp only [show dLo mv + ((d - dLo mv).toNat : ℤ) = d by omega] at h2
  have hpar1 : (((mv : ℤ) - d) % 2 != 0) = false := by rw [hev1]; decide
  rw [if_neg (by rw [hpar1]; decide)] at h2
  have h3 := all_range_of h2 hb2
  have hpar2 : ((b + mv) % 2 != 0) = false := by rw [hev2]; decide
  rw [if_neg (by rw [hpar2]; decide)] at h3
  simpa only [Bool.and_eq_true, beq_iff_eq] using h3

lemma checkMiss6_point {mv : ℕ} {d : ℤ} {b : ℕ}
    (hmv1 : 1 ≤ mv) (hmv8 : mv ≤ 8) (hdlo : dLo mv ≤ d) (hdhi : d ≤ 3 * (mv : ℤ))
    (hev1 : ((mv : ℤ) - d) % 2 = 0) (hb2 : b < 2) (hev2 : (b + mv) % 2 = 0) :
    let u := (b + mv) / 2
    let a := (-(b : ℤ) - d) / 2
    gKnown grid6List u a (b : ℤ) = true ∧
      gLive grid6List u a (b : ℤ) = tbl1Bit 11 (u % 16) d mv :=
  extract_miss6 grid6List.length (packGridNat grid6List) checkMiss6_ok
    hmv1 hmv8 hdlo hdhi hev1 hb2 hev2

theorem tbl1_sound_6s {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (a b : ℤ)
    (hb0 : 0 ≤ b) (hba : b - a < 2 * (2 : ℤ)^m)
    (hmv0 : b ≤ 2 * (u : ℤ)) (hmv8 : 2 * (u : ℤ) - b ≤ 8)
    (hdlo : dLo (2 * (u : ℤ) - b).toNat ≤ -2 * a - b) :
    let s := (2 : ℤ)^m
    let mv := (2 * (u : ℤ) - b).toNat
    let td := min 11 (2 * s - 1 - (b - a)).toNat
    ((10 * s + a, 8 * s + b) ∈ gen (6 * 2^m + u)) ↔
      tbl1Bit td (u % 16) (-2 * a - b) mv = true := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u generalizing a b with
  | zero =>
    intro s mv td
    have hs_def : s = (2 : ℤ)^m := rfl
    have hmv_def : mv = (2 * ((0 : ℕ) : ℤ) - b).toNat := rfl
    have hb_eq : b = 0 := by omega
    have hmv_eq : mv = 0 := by omega
    rw [← hmv_def] at hdlo
    by_cases hdhi : 3 * (mv : ℤ) < -2 * a - b
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      exact d2_empty_6s_top8 hm 0 a b hb0 hmv8 (by omega) hba
    · have hpt := checkTbl1Point_of (td := td) (um := 0) (mv := mv) (d := -2 * a - b)
        (Nat.min_le_left _ _) (by decide) (by omega) hdlo (by omega)
      unfold checkTbl1Point at hpt
      rw [show (mv == 0) = true by rw [hmv_eq]; rfl, if_pos rfl, beq_iff_eq, Nat.zero_mod] at hpt
      have hcell0 : (10 * s + a, 8 * s + b) = (10 * (2 : ℤ)^m + a, 8 * (2 : ℤ)^m + 2 * ((0 : ℕ) : ℤ)) :=
        Prod.ext rfl (by rw [hs_def, hb_eq]; ring)
      rw [Nat.zero_mod, hpt, hcell0,
          row_b2u_6s (by omega : 4 ≤ m) 0 a (by omega) (by omega)]
      have hdlo0 : dLo 0 ≤ -2 * a - 2 * ((0 : ℕ) : ℤ) := by rw [hmv_eq] at hdlo; omega
      have hrm := row_m0_iff 0 a hdlo0
      rw [hrm]
      simp only [hb_eq, Nat.cast_zero, mul_zero, Nat.zero_mod]
  | succ v ih =>
    intro s mv td
    have hs_def : s = (2 : ℤ)^m := rfl
    have hv1Z : ((v + 1 : ℕ) : ℤ) = (v : ℤ) + 1 := by push_cast; ring
    set u := v + 1
    have huZ : (u : ℤ) = (v : ℤ) + 1 := hv1Z
    set d : ℤ := -2 * a - b
    have hd_def : d = -2 * a - b := rfl
    have hmv_def : mv = (2 * (u : ℤ) - b).toNat := rfl
    have hmvZ : (mv : ℤ) = 2 * (u : ℤ) - b := Int.toNat_of_nonneg (by omega)
    rw [← hmv_def] at hdlo
    have hdlo_val : -54 + 5 * (mv : ℤ) ≤ -2 * a - b := hdlo
    by_cases hdhi : 3 * (mv : ℤ) < d
    · rw [tbl1Bit_out_hi _ _ _ _ hdhi]
      simp only [Bool.false_eq_true, iff_false]
      exact d2_empty_6s_top8 hm u a b hb0 hmv8 (by omega) hba
    have hpt := checkTbl1Point_of (td := td) (um := u % 16) (mv := mv) (d := d)
      (Nat.min_le_left _ _) (Nat.mod_lt _ (by decide)) (by omega) hdlo (by omega)
    by_cases hmv0_case : mv = 0
    · unfold checkTbl1Point at hpt
      rw [show (mv == 0) = true by rw [hmv0_case]; rfl, if_pos rfl, beq_iff_eq,
          Nat.mod_mod] at hpt
      have hb2u : b = 2 * (u : ℤ) := by omega
      have hdlo0 : dLo 0 ≤ -2 * a - 2 * (u : ℤ) := by rw [hmv0_case] at hdlo; omega
      have hrm := row_m0_iff u a hdlo0
      have hd2u : d = -2 * a - 2 * (u : ℤ) := by omega
      rw [hpt, hb2u, row_b2u_6s (by omega : 4 ≤ m) u a (by omega) (by omega), hrm, hd2u]
    have hmv_ge1 : 1 ≤ mv := by omega
    by_cases hbase : b ≤ 1
    · let bn : ℕ := b.toNat
      have hbnZ : (bn : ℤ) = b := Int.toNat_of_nonneg hb0
      have hbn2 : bn < 2 := by omega
      have hev1 : ((mv : ℤ) - d) % 2 = 0 := by omega
      have hev2 : (bn + mv) % 2 = 0 := by omega
      have hu_eq : (bn + mv) / 2 = u := by omega
      have ha_eq : (-(bn : ℤ) - d) / 2 = a := by omega
      have hba13 : b - a ≤ 13 := by omega
      have htd11 : td = 11 := by dsimp only [td]; omega
      have hm6p := checkMiss6_point hmv_ge1 (by omega) hdlo (by omega) hev1 hbn2 hev2
      dsimp only at hm6p
      rw [hu_eq, ha_eq, hbnZ] at hm6p
      rw [htd11]
      exact (gKnown_6s hm hm6p.1).trans (by rw [hm6p.2])
    have hb2 : 2 ≤ b := by omega
    unfold checkTbl1Point at hpt
    rw [show (mv == 0) = false by exact beq_eq_false_iff_ne.mpr hmv0_case, if_neg (by decide),
        if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    dsimp only at hpt
    have hup_eq : ((u % 16) + 15) % 16 = v % 16 := by dsimp only [u]; omega
    rw [hup_eq] at hpt
    have hold_iff : ((10 * s + a, 8 * s + b) ∈ gen (6 * 2^m + v)) ↔
        (if 2 ≤ mv then tbl1Bit td (v % 16) d (mv - 2) else false) = true := by
      by_cases hmv2 : 2 ≤ mv
      · rw [if_pos hmv2]
        have hmv2_eq : (2 * (v : ℤ) - b).toNat = mv - 2 := by omega
        have hih := ih a b hb0 hba (by omega) (by omega)
          (by rw [hmv2_eq]; unfold dLo at hdlo ⊢; omega)
        dsimp only at hih
        rwa [hmv2_eq] at hih
      · rw [if_neg hmv2]
        simp only [Bool.false_eq_true, iff_false]
        exact upper_6s (by omega : 4 ≤ m) v a b (by omega) (by omega) (by omega)
    by_cases hpar_wrong : (((mv : ℤ) + d) / 2) % 2 ≠ 0
    · rw [if_pos (decide_eq_true hpar_wrong), beq_iff_eq] at hpt
      have hcast_t : (((6 * 2^m + v) + 1 : ℕ) : ℤ) = 6 * s + (u : ℤ) := by
        rw [hs_def, show (6 * 2^m + v) + 1 = 6 * 2^m + u by omega]; push_cast; ring
      rw [hpt, show 6 * 2^m + u = (6 * 2^m + v) + 1 by dsimp only [u]; omega,
          mem_succ_iff_of_wrong_par (by rw [hcast_t]; omega)]
      exact hold_iff
    rw [if_neg (by rw [decide_eq_true_eq]; omega)] at hpt
    by_cases halready : (decide (2 ≤ mv) && tbl1Bit td (v % 16) d (mv - 2)) = true
    · rw [if_pos halready, beq_iff_eq] at hpt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at halready
      have hlive_v : (10 * s + a, 8 * s + b) ∈ gen (6 * 2^m + v) := by
        rw [hold_iff, if_pos halready.1]; exact halready.2
      exact iff_of_true (KnightBits.gen_le (by dsimp only [u]; omega) hlive_v) hpt
    rw [if_neg halready, beq_iff_eq] at hpt
    have hdead_v : (10 * s + a, 8 * s + b) ∉ gen (6 * 2^m + v) := by
      rw [hold_iff]
      by_cases h2 : 2 ≤ mv
      · rw [if_pos h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at halready
        exact halready h2
      · rw [if_neg h2]; decide
    have hnb : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
        (((10 * s + a + dx, 8 * s + b + dy) ∈ gen (6 * 2^m + v)) ↔
          tbl1NbVal td (v % 16) mv d dx dy = true) := by
      intro dx dy hst
      have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
                  (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
        simpa [steps] using hst
      let aq := a + dx
      let bq := b + dy
      have hpt_eq : (10 * s + a + dx, 8 * s + b + dy) = (10 * s + aq, 8 * s + bq) :=
        Prod.ext (by dsimp only [aq]; ring) (by dsimp only [bq]; ring)
      rw [hpt_eq]
      have hbq0 : 0 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
      unfold tbl1NbVal
      dsimp only
      set rem : ℤ := (td : ℤ) - (dy - dx)
      by_cases hc1 : (decide (td < 11) && decide (rem = -1)) = true
      · rw [if_pos hc1]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        simp only [Bool.false_eq_true, iff_false]
        have hdiag_eq : 10 * s + aq = 8 * s + bq := by
          dsimp only [td, rem, aq, bq] at hc1 ⊢; omega
        rw [hdiag_eq]
        exact diagonal_dark (6 * 2^m + v) (8 * s + bq) (by omega)
      rw [if_neg hc1]
      by_cases hc2 : (decide (td < 11) && decide (rem < -1)) = true
      · rw [if_pos hc2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
        have htdZ : (td : ℤ) = 2 * s - 1 - (b - a) := by dsimp only [td] at hc2 ⊢; omega
        let aq' := bq - 2 * s
        let bq' := aq + 2 * s
        have hsw : ((10 * s + aq, 8 * s + bq) ∈ gen (6 * 2^m + v)) ↔
            ((10 * s + aq', 8 * s + bq') ∈ gen (6 * 2^m + v)) := by
          rw [← gen_sw (6 * 2^m + v) (10 * s + aq) (8 * s + bq)]
          have heq : (8 * s + bq, 10 * s + aq) = (10 * s + aq', 8 * s + bq') :=
            Prod.ext (by dsimp only [aq']; ring) (by dsimp only [bq']; ring)
          rw [heq]
        rw [hsw]
        set mq : ℤ := (mv : ℤ) - 3 - (td : ℤ) - dx
        have hmq_eq : mq = 2 * (v : ℤ) - bq' := by
          dsimp only [mq, bq', aq]; omega
        have hdq_eq : d + 1 + (td : ℤ) - dx - 2 * dy = -2 * aq' - bq' := by
          dsimp only [d, aq', bq', aq, bq] at htdZ ⊢; omega
        have hba' : bq' - aq' < 2 * s := by
          dsimp only [aq', bq', aq, bq, rem] at hc2 htdZ ⊢; omega
        have htdq_eq : min 11 (-2 - rem).toNat = min 11 (2 * s - 1 - (bq' - aq')).toNat := by
          congr 1; dsimp only [rem, aq', bq', aq, bq] at htdZ ⊢; omega
        have hbq0' : 0 ≤ bq' := by
          dsimp only [bq', aq]
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
        by_cases hmq0 : 0 ≤ mq
        · rw [if_pos hmq0, htdq_eq, hdq_eq]
          have hmq_nat : mq.toNat = (2 * (v : ℤ) - bq').toNat := by rw [hmq_eq]
          have hdlo_q := (dLo_step_refl (by omega) hdlo hst hmq0).1
          change dLo mq.toNat ≤ _ at hdlo_q
          rw [hdq_eq, hmq_nat] at hdlo_q
          have hih := ih aq' bq' hbq0' hba' (by omega)
            (by have := (dLo_step_refl (by omega) hdlo hst hmq0).2; omega) hdlo_q
          dsimp only at hih
          rwa [hmq_nat]
        · rw [if_neg hmq0]
          simp only [Bool.false_eq_true, iff_false]
          exact upper_6s (by omega : 4 ≤ m) v aq' bq'
            (by dsimp only [aq', bq', aq, bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega)
            (by omega) (by omega)
      rw [if_neg hc2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
      have hba_q : bq - aq < 2 * s := by
        dsimp only [td, rem, aq, bq] at hc1 hc2 ⊢; omega
      set mq : ℤ := (mv : ℤ) - 2 - dy
      have hmq_eq : mq = 2 * (v : ℤ) - bq := by dsimp only [mq, bq]; omega
      have hdq_eq : d - (2 * dx + dy) = -2 * aq - bq := by dsimp only [d, aq, bq]; ring
      by_cases hmq0 : 0 ≤ mq
      · rw [if_pos hmq0, hdq_eq]
        have hmq_nat : mq.toNat = (2 * (v : ℤ) - bq).toNat := by rw [hmq_eq]
        have hdlo_q := (dLo_step_unrefl (by omega) hdlo hst hmq0).1
        change dLo mq.toNat ≤ _ at hdlo_q
        rw [hdq_eq, hmq_nat] at hdlo_q
        have hih := ih aq bq hbq0 hba_q (by omega)
          (by have := (dLo_step_unrefl (by omega) hdlo hst hmq0).2; omega) hdlo_q
        dsimp only at hih
        rw [hmq_nat]
        by_cases htd11 : td = 11
        · rw [show (td == 11) = true by rw [htd11]; rfl, if_pos rfl]
          have hge7 : 7 ≤ min 11 (2 * s - 1 - (bq - aq)).toNat := by
            dsimp only [td, aq, bq] at htd11 ⊢; rcases hst' with h|h|h|h|h|h|h|h <;> omega
          rwa [tbl1Bit_ge7 _ _ _ _ hge7] at hih
        · rw [show (td == 11) = false by exact beq_eq_false_iff_ne.mpr htd11, if_neg (by decide)]
          have hrem_eq : rem.toNat = (2 * s - 1 - (bq - aq)).toNat := by
            dsimp only [td, rem, aq, bq] at htd11 hc1 hc2 ⊢; omega
          rwa [hrem_eq]
      · rw [if_neg hmq0]
        simp only [Bool.false_eq_true, iff_false]
        exact upper_6s (by omega : 4 ≤ m) v aq bq
          (by dsimp only [aq, bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega)
          (by omega) (by omega)
    rw [hpt, show 6 * 2^m + u = (6 * 2^m + v) + 1 by dsimp only [u]; omega]
    exact step_iff_of_nb_eq hdead_v
      (hnb 1 2 (by decide)) (hnb 2 1 (by decide)) (hnb (-1) 2 (by decide)) (hnb (-2) 1 (by decide))
      (hnb 1 (-2) (by decide)) (hnb 2 (-1) (by decide)) (hnb (-1) (-2) (by decide)) (hnb (-2) (-1) (by decide))

/-! ## Section 6: `dom_sound`, `sector_transfer`, and Leaves 8 & 9 -/

lemma inDomMod_xm_mod (td : ℕ) (xm d : ℤ) :
    inDomMod td (xm % 16) d = inDomMod td xm d := by
  unfold inDomMod; rw [Int.emod_emod]

lemma predDomMod_xm_mod (td : ℕ) (xm delta d : ℤ) :
    predDomMod td (xm % 16) delta d = predDomMod td xm delta d := by
  unfold predDomMod; rw [Int.emod_emod]

lemma predDomMod_mono (td : ℕ) (xm d1 d2 d : ℤ) (hle : d1 ≤ d2)
    (h1 : predDomMod td xm d1 d = true) :
    predDomMod td xm d2 d = true := by
  unfold predDomMod at h1 ⊢
  dsimp only at h1 ⊢
  split_ifs at h1 ⊢
  · rw [decide_eq_true_eq] at h1 ⊢; omega
  · rw [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, by omega⟩
  · rw [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, by omega⟩
  · rw [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, by omega⟩
  · rw [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, by omega⟩
  · rw [decide_eq_true_eq] at h1 ⊢
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨ha, by omega⟩
    · exact Or.inr ⟨ha, by omega⟩

lemma predDomMod_of_neg (td : ℕ) (xm dl d : ℤ) (hneg : 2 * dl + d < 0) :
    predDomMod td xm dl d = false := by
  unfold predDomMod
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  all_goals
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
    apply decide_eq_false
    omega

lemma predDomMod_sandwich (td : ℕ) (xm dl0 dl d : ℤ) (hle : dl0 ≤ dl)
    (heq : predDomMod td xm dl0 d = predDomMod td xm 1 d) :
    predDomMod td xm dl d = predDomMod td xm dl0 d := by
  by_cases h1 : 1 ≤ dl
  · rw [predDomMod_ge1 td xm dl d h1, heq]
  · cases hval : predDomMod td xm dl0 d
    · cases hdl : predDomMod td xm dl d
      · rfl
      · have hm1 := predDomMod_mono td xm dl 1 d (by omega) hdl
        rw [← heq, hval] at hm1
        exact Bool.noConfusion hm1
    · exact predDomMod_mono td xm dl0 dl d hle hval

lemma inDomMod_bounds {td : ℕ} {xm d : ℤ} (h : inDomMod td xm d = true) :
    -8 ≤ d ∧ d ≤ 12 ∧ (8 ≤ d → td ≤ 3) ∧
    (td = 11 → -4 ≤ d ∧ d ≤ 7 ∧ (d = 7 → (xm % 16) % 4 = 3)) := by
  unfold inDomMod isExtraCorner at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨by omega, by omega, fun _ => by omega, fun _ => ⟨by omega, by omega, fun _ => by omega⟩⟩

lemma inDomMod_of_0_5 (td : ℕ) (xm d : ℤ) (h : 0 ≤ d ∧ d ≤ 5) :
    inDomMod td xm d = true := by
  unfold inDomMod
  rw [decide_eq_true h]
  simp

def checkDomEdge7N (l2 gn2 : ℕ) : Bool :=
  (List.range 5).all fun off =>
    let t := 12 + off
    (gnKnown l2 gn2 t (-17) 24 &&
      (gnLive l2 gn2 t (-17) 24 == tbl1Bit 11 (t % 16) (-2 * (-17) - 24) (2 * (t : ℤ) - 24).toNat)) &&
    (gnKnown l2 gn2 t (-18) 25 &&
      (gnLive l2 gn2 t (-18) 25 == tbl1Bit 11 (t % 16) (-2 * (-18) - 25) (2 * (t : ℤ) - 25).toNat))

theorem checkDomEdge7_ok :
    checkDomEdge7N 27 (packGridNat grid2List) = true := by
  have h : withNat (packGridNat grid2List) (fun gn2 => checkDomEdge7N 27 gn2) = true := by
    decide +kernel
  rwa [withNat_eq] at h

private lemma extract_domEdge7 (l2 gn2 : ℕ) (hok : checkDomEdge7N l2 gn2 = true)
    (t : ℕ) (ht12 : 12 ≤ t) (ht16 : t ≤ 16) :
    (gnKnown l2 gn2 t (-17) 24 = true ∧
      gnLive l2 gn2 t (-17) 24 = tbl1Bit 11 (t % 16) (-2 * (-17) - 24) (2 * (t : ℤ) - 24).toNat) ∧
    (gnKnown l2 gn2 t (-18) 25 = true ∧
      gnLive l2 gn2 t (-18) 25 = tbl1Bit 11 (t % 16) (-2 * (-18) - 25) (2 * (t : ℤ) - 25).toNat) := by
  unfold checkDomEdge7N at hok
  have h1 := all_range_of hok (i := t - 12) (by omega)
  simp only [show 12 + (t - 12) = t by omega, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

lemma domEdge7_sound {m : ℕ} (hm : 5 ≤ m) (t : ℕ) (a b : ℤ)
    (hpair : (a = -17 ∧ b = 24) ∨ (a = -18 ∧ b = 25))
    (ht12 : 12 ≤ t) (ht16 : t ≤ 16) :
    let s := (2 : ℤ)^m
    let td := min 11 (2 * s - 1 - (b - a)).toNat
    ((4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + t)) ↔
      tbl1Bit td (t % 16) (-2 * a - b) (2 * (t : ℤ) - b).toNat = true := by
  intro s td
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have htd11 : td = 11 := by
    dsimp only [td]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [htd11]
  have hex := checkDomEdge7_ok
  rw [← grid2List_length] at hex
  have hpt := extract_domEdge7 grid2List.length (packGridNat grid2List) hex t ht12 ht16
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (gKnown_2s hm hpt.1.1).trans (by unfold gLive; rw [hpt.1.2])
  · exact (gKnown_2s hm hpt.2.1).trans (by unfold gLive; rw [hpt.2.2])

private lemma extract_domBase1415 (l2 gn2 l6 gn6 : ℕ)
    (hbase : checkDomBase1415N l2 gn2 l6 gn6 = true)
    (X d : ℤ) (hX : X = 14 ∨ X = 15) (hd4 : -4 ≤ d) (hd7 : d ≤ 7)
    (hdom : inDomMod 11 X d = true) :
    ∃ tau : ℕ, 1 ≤ tau ∧ tau ≤ 20 ∧
      (∀ i ≤ tau,
        (gnKnown l2 gn2 i (-X) (2 * X - d) = true ∧
         gnLive l2 gn2 i (-X) (2 * X - d) = predDomMod 11 X ((i : ℤ) - X) d) ∧
        (gnKnown l6 gn6 i (-X) (2 * X - d) = true ∧
         gnLive l6 gn6 i (-X) (2 * X - d) = predDomMod 11 X ((i : ℤ) - X) d)) ∧
      gnLockedAt l2 gn2 tau (-X) (2 * X - d) = true ∧
      gnLockedAt l6 gn6 tau (-X) (2 * X - d) = true ∧
      predDomMod 11 X ((tau : ℤ) - X) d = predDomMod 11 X 1 d := by
  have hXn : X.toNat ∈ ([14, 15] : List ℕ) := by rcases hX with rfl | rfl <;> decide
  have hx1 := List.all_eq_true.mp hbase X.toNat hXn
  have hXZ : ((X.toNat : ℕ) : ℤ) = X := by omega
  dsimp only at hx1
  rw [hXZ] at hx1
  have hx2 := all_range_of hx1 (i := (d + 4).toNat) (by omega)
  rw [show (((d + 4).toNat : ℤ) - 4) = d by omega,
      if_neg (by rw [hdom]; decide)] at hx2
  obtain ⟨k, hk20, htau⟩ := any_range_of hx2
  simp only [Bool.and_eq_true, beq_iff_eq] at htau
  obtain ⟨⟨⟨hall, hlk2⟩, hlk6⟩, hsand⟩ := htau
  refine ⟨k + 1, by omega, by omega, fun i hi => ?_, hlk2, hlk6, hsand⟩
  have hi_ok := all_range_of hall (by omega : i < k + 1 + 1)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi_ok
  exact ⟨⟨hi_ok.1.1.1, hi_ok.1.1.2⟩, ⟨hi_ok.1.2, hi_ok.2⟩⟩

lemma dom_base_14_15 {m : ℕ} (hm : 5 ≤ m) (side : ℕ) (hside : side = 2 ∨ side = 6)
    (u : ℕ) (X d : ℤ) (hX : X = 14 ∨ X = 15)
    (hba : (2 * X - d) - (-X) < 2 * (2 : ℤ)^m)
    (hdom : inDomMod (min 11 (2 * (2 : ℤ)^m - 1 - ((2 * X - d) - (-X))).toNat) X d = true) :
    let s := (2 : ℤ)^m
    let t0 := if side = 2 then 2 * 2^m else 6 * 2^m
    let vx := if side = 2 then 4 * s else 10 * s
    let vy := if side = 2 then 2 * s else 8 * s
    ((vx + (-X), vy + (2 * X - d)) ∈ gen (t0 + u)) ↔
      predDomMod (min 11 (2 * s - 1 - ((2 * X - d) - (-X))).toNat) X ((u : ℤ) - X) d = true := by
  intro s t0 vx vy
  have hs_def : s = (2 : ℤ)^m := rfl
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hd4_lo : -4 ≤ d := by
    unfold inDomMod isExtraCorner at hdom
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdom
    omega
  have htd11 : min 11 (2 * s - 1 - ((2 * X - d) - (-X))).toNat = 11 := by
    rw [hs_def]; omega
  have htd11' : min 11 (2 * (2 : ℤ)^m - 1 - ((2 * X - d) - (-X))).toNat = 11 := htd11
  rw [htd11'] at hdom
  rw [htd11]
  have hd47 := (inDomMod_bounds hdom).2.2.2 rfl
  obtain ⟨tau, htau1, _, hall, hlk2, hlk6, hsand⟩ :=
    extract_domBase1415 grid2List.length (packGridNat grid2List) grid6List.length (packGridNat grid6List)
      checkDomBase1415_ok X d hX hd47.1 hd47.2.1 hdom
  have hstep_i : ∀ i ≤ tau,
      (((vx + (-X), vy + (2 * X - d)) ∈ gen (t0 + i)) ↔
        predDomMod 11 X ((i : ℤ) - X) d = true) := by
    intro i hi
    obtain ⟨h2i, h6i⟩ := hall i hi
    rcases hside with rfl | rfl
    · simp only [t0, vx, vy, if_true]
      exact (gKnown_2s hm h2i.1).trans (by unfold gLive; rw [h2i.2])
    · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
      exact (gKnown_6s hm h6i.1).trans (by unfold gLive; rw [h6i.2])
  by_cases hle : u ≤ tau
  · exact hstep_i u hle
  · rw [predDomMod_sandwich 11 X ((tau : ℤ) - X) ((u : ℤ) - X) d (by omega) hsand]
    rcases hside with rfl | rfl
    · simp only [t0, vx, vy, if_true] at hstep_i ⊢
      rw [KnightSettle.stable (by omega : 0 < 2 * 2^m + tau) (by omega) (gLockedAt_2s hm hlk2)]
      exact hstep_i tau le_rfl
    · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false] at hstep_i ⊢
      rw [KnightSettle.stable (by omega : 0 < 6 * 2^m + tau) (by omega) (gLockedAt_6s hm hlk6)]
      exact hstep_i tau le_rfl

theorem dom_sound {m : ℕ} (hm : 5 ≤ m) (side : ℕ) (hside : side = 2 ∨ side = 6)
    (u : ℕ) (a b : ℤ) (hX14 : 14 ≤ -a) (hb0 : 0 ≤ b)
    (hba : b - a < 2 * (2 : ℤ)^m)
    (hdom : inDomMod (min 11 (2 * (2 : ℤ)^m - 1 - (b - a)).toNat) (-a) (-2 * a - b) = true) :
    let s := (2 : ℤ)^m
    let t0 := if side = 2 then 2 * 2^m else 6 * 2^m
    let vx := if side = 2 then 4 * s else 10 * s
    let vy := if side = 2 then 2 * s else 8 * s
    let td := min 11 (2 * s - 1 - (b - a)).toNat
    ((vx + a, vy + b) ∈ gen (t0 + u)) ↔
      predDomMod td (-a) ((u : ℤ) - (-a)) (-2 * a - b) = true := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u using Nat.strong_induction_on generalizing a b with
  | h u ih =>
    intro s t0 vx vy td
    have hs_def : s = (2 : ℤ)^m := rfl
    set X := -a
    set d := -2 * a - b
    have hb_eq : b = 2 * X - d := by dsimp only [X, d]; ring
    have ha_eq : a = -X := by dsimp only [X]; ring
    by_cases hX15 : X ≤ 15
    · have h1415 : X = 14 ∨ X = 15 := by omega
      have hdb := dom_base_14_15 hm side hside u X d h1415
        (by rw [← hb_eq, ← ha_eq]; exact hba)
        (by rw [← hb_eq, ← ha_eq]; exact hdom)
      dsimp only at hdb
      rwa [← hb_eq, ← ha_eq] at hdb
    have hX16 : 16 ≤ X := by omega
    have hd_b := inDomMod_bounds hdom
    have htd_eq_of_lt : td < 11 → (td : ℤ) = 2 * s - 1 - (3 * X - d) := by
      intro hlt11; dsimp only [td] at hlt11 ⊢; omega
    have hab_ge10 : 11 ≤ a + b ∨ (td = 11 ∧ X = 16 ∧ d = 6 ∧ a = -16 ∧ b = 26) := by
      by_cases hlt11 : td < 11
      · left
        have htdZ := htd_eq_of_lt hlt11
        have h83 := hd_b.2.2.1
        omega
      · have htd11 : td = 11 := by dsimp only [td] at hlt11 ⊢; omega
        obtain ⟨hd4, hd7, hd7_mod⟩ := hd_b.2.2.2 htd11
        by_cases hd7_eq : d = 7
        · left; have := hd7_mod hd7_eq; omega
        · by_cases h11 : 11 ≤ a + b
          · exact Or.inl h11
          · right; refine ⟨htd11, by omega, by omega, by omega, by omega⟩
    have hab8 : 8 ≤ a + b := by rcases hab_ge10 with h | h <;> omega
    -- Soundness of domNbState for any time t' < u with dt_arg representing t' - X:
    have hnb_sound : ∀ (t' : ℕ) (dt_arg dx dy : ℤ),
        t' < u → (dx, dy) ∈ steps →
        ((dt_arg < 22 ∧ (t' : ℤ) - X = dt_arg) ∨ (dt_arg = 22 ∧ 22 ≤ (t' : ℤ) - X)) →
        let st := domNbState td (X % 16) d dt_arg dx dy
        (st.2 = true → st.1 = true) ∧
        (st.1 = true → (((vx + a + dx, vy + b + dy) ∈ gen (t0 + t')) ↔ st.2 = true)) := by
      intro t' dt_arg dx dy ht'_lt hstep_xy hdt_mode
      have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
                  (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
        simpa [steps] using hstep_xy
      dsimp only
      unfold domNbState
      dsimp only
      set rem : ℤ := (td : ℤ) - (dy - dx)
      by_cases hc1 : (decide (td < 11) && decide (rem = -1)) = true
      · rw [if_pos hc1]
        refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        simp only [Bool.false_eq_true, iff_false]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        have htdZ := htd_eq_of_lt hc1.1
        have hdiag_eq : vx + a + dx = vy + b + dy := by
          rcases hside with rfl | rfl <;>
            simp only [vx, vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;>
            (dsimp only [rem, X, d] at hc1 htdZ ⊢; omega)
        rw [hdiag_eq]
        have hpos_xy : vy + b + dy ≠ 0 := by
          rcases hside with rfl | rfl <;>
            simp only [vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;>
            (rcases hst' with h|h|h|h|h|h|h|h <;> omega)
        exact diagonal_dark (t0 + t') (vy + b + dy) hpos_xy
      rw [if_neg hc1]
      let refl : Bool := decide (td < 11) && decide (rem < -1)
      let aq_s : ℤ := if refl then (b + dy) - 2 * s else a + dx
      let bq_s : ℤ := if refl then (a + dx) + 2 * s else b + dy
      have hsw_nb : ((vx + a + dx, vy + b + dy) ∈ gen (t0 + t')) ↔
          ((vx + aq_s, vy + bq_s) ∈ gen (t0 + t')) := by
        dsimp only [aq_s, bq_s, refl]
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · rw [if_pos hr, if_pos hr, ← gen_sw (t0 + t') (vx + a + dx) (vy + b + dy)]
          have heq : (vy + b + dy, vx + a + dx) = (vx + (b + dy - 2 * s), vy + (a + dx + 2 * s)) := by
            rcases hside with rfl | rfl <;>
              simp only [vx, vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;>
              (ext <;> dsimp only <;> ring)
          rw [heq]
        · rw [if_neg hr, if_neg hr]
          have heq : (vx + a + dx, vy + b + dy) = (vx + (a + dx), vy + (b + dy)) :=
            Prod.ext (by ring) (by ring)
          rw [heq]
      set tdq : ℕ :=
        if decide (td < 11) && decide (rem < -1) then min 11 (-2 - rem).toNat
        else if td == 11 then 11 else min 11 rem.toNat
      set dX : ℤ := if decide (td < 11) && decide (rem < -1) then 1 + (td : ℤ) - dy else -dx
      set dq : ℤ := if decide (td < 11) && decide (rem < -1) then d + 1 + (td : ℤ) - dx - 2 * dy else d - (2 * dx + dy)
      set xmq := (X % 16 + dX) % 16
      set dlq := dt_arg - dX
      set mvq := 2 * dlq + dq
      have hXq_eq : -aq_s = X + dX := by
        dsimp only [aq_s, dX, refl]
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · rw [if_pos hr, if_pos hr]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          have htdZ := htd_eq_of_lt hr.1
          omega
        · rw [if_neg hr, if_neg hr]; dsimp only [X]; ring
      have hdq_eq : dq = -2 * aq_s - bq_s := by
        dsimp only [aq_s, bq_s, dq, refl]
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · rw [if_pos hr, if_pos hr, if_pos hr]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          have htdZ := htd_eq_of_lt hr.1
          omega
        · rw [if_neg hr, if_neg hr, if_neg hr]; dsimp only [d]; ring
      have hdX_ge : -2 ≤ dX ∧ dX ≤ 13 := by
        dsimp only [dX]
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · rw [if_pos hr]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
        · rw [if_neg hr]
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
      have hXq14 : 14 ≤ -aq_s := by omega
      have hbq_s0 : 0 ≤ bq_s := by
        have h2aq : 2 * (-aq_s) - dq = bq_s := by omega
        dsimp only [dq] at h2aq
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · rw [if_pos hr] at h2aq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
        · rw [if_neg hr] at h2aq
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
      have habq_case : 8 ≤ aq_s + bq_s ∨
          ((aq_s = -17 ∧ bq_s = 24) ∨ (aq_s = -18 ∧ bq_s = 25)) := by
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · left
          dsimp only [aq_s, bq_s, refl]; rw [if_pos hr, if_pos hr]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hab_ge10 with h11 | ⟨htd11, _⟩
          · rcases hst' with h|h|h|h|h|h|h|h <;> omega
          · omega
        · dsimp only [aq_s, bq_s, refl]; rw [if_neg hr, if_neg hr]
          rcases hab_ge10 with h11 | ⟨_, _, _, ha16, hb26⟩
          · left; rcases hst' with h|h|h|h|h|h|h|h <;> omega
          · rw [ha16, hb26]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
      have hba_s : bq_s - aq_s < 2 * s ∧
          (tdq = min 11 (2 * s - 1 - (bq_s - aq_s)).toNat ∨
           (tdq = 11 ∧ 8 ≤ min 11 (2 * s - 1 - (bq_s - aq_s)).toNat)) := by
        dsimp only [aq_s, bq_s, tdq, refl]
        by_cases hr : (decide (td < 11) && decide (rem < -1)) = true
        · rw [if_pos hr, if_pos hr, if_pos hr]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          have htdZ := htd_eq_of_lt hr.1
          dsimp only [rem] at hr ⊢
          refine ⟨by omega, Or.inl (by congr 1; omega)⟩
        · rw [if_neg hr, if_neg hr, if_neg hr]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hr
          by_cases htd11 : td = 11
          · rw [show (td == 11) = true by rw [htd11]; rfl, if_pos rfl]
            dsimp only [td] at htd11
            refine ⟨by rcases hst' with h|h|h|h|h|h|h|h <;> omega,
                    Or.inr ⟨rfl, by rcases hst' with h|h|h|h|h|h|h|h <;> omega⟩⟩
          · rw [show (td == 11) = false by exact beq_eq_false_iff_ne.mpr htd11, if_neg (by decide)]
            have hlt11 : td < 11 := by dsimp only [td] at htd11 ⊢; omega
            have htdZ := htd_eq_of_lt hlt11
            dsimp only [rem] at hc1 hr ⊢
            refine ⟨by omega, Or.inl (by congr 1; omega)⟩
      set tdq_act := min 11 (2 * s - 1 - (bq_s - aq_s)).toNat
      have hxmq_mod : xmq = (-aq_s) % 16 := by rw [hXq_eq]; dsimp only [xmq]; omega
      by_cases hmvq_neg : mvq < 0
      · rw [if_pos hmvq_neg]
        refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        simp only [Bool.false_eq_true, iff_false]
        rw [hsw_nb]
        have hdt_lt22 : dt_arg < 22 := by
          rcases hdt_mode with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exfalso; dsimp only [mvq, dlq, dq] at hmvq_neg
            split_ifs at hmvq_neg <;> (rcases hst' with h|h|h|h|h|h|h|h <;> omega)
        have ht'Z : (t' : ℤ) - X = dt_arg := (hdt_mode.resolve_right (by omega)).2
        have h2t_lt : 2 * (t' : ℤ) < bq_s := by
          dsimp only [mvq, dlq] at hmvq_neg; omega
        rcases hside with rfl | rfl
        · simp only [t0, vx, vy, if_true]
          exact upper_2s (by omega : 4 ≤ m) t' aq_s bq_s (by omega) h2t_lt (by omega)
        · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
          exact upper_6s (by omega : 4 ≤ m) t' aq_s bq_s (by omega) h2t_lt (by omega)
      rw [if_neg hmvq_neg]
      by_cases htbl1_br : (decide (dt_arg < 22 ∧ 0 ≤ mvq ∧ mvq ≤ 8 ∧ dLo mvq.toNat ≤ dq ∧ dq ≤ 24)) = true
      · rw [if_pos htbl1_br]
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        rw [hsw_nb]
        simp only [decide_eq_true_eq] at htbl1_br
        have ht'Z : (t' : ℤ) - X = dt_arg := (hdt_mode.resolve_right (by omega)).2
        have hmvq_eq : mvq = 2 * (t' : ℤ) - bq_s := by dsimp only [mvq, dlq]; omega
        have humq_eq : ((xmq + dlq) % 16).toNat = t' % 16 := by
          rw [hxmq_mod, hXq_eq]; dsimp only [dlq]; omega
        rw [humq_eq]
        have htdq_tbl : tbl1Bit tdq (t' % 16) dq mvq.toNat = tbl1Bit tdq_act (t' % 16) (-2 * aq_s - bq_s) (2 * (t' : ℤ) - bq_s).toNat := by
          rw [← hmvq_eq, ← hdq_eq]
          rcases hba_s.2 with hsame | ⟨htdq11, hge8⟩
          · rw [hsame]
          · rw [htdq11]; exact (tbl1Bit_ge7 tdq_act _ _ _ (by omega)).symm
        rw [htdq_tbl]
        rcases hside with rfl | rfl
        · simp only [t0, vx, vy, if_true]
          rcases habq_case with habq8 | hpair
          · exact tbl1_sound_2s hm t' aq_s bq_s habq8 hbq_s0 hba_s.1
              (by omega) (by omega) (by rw [← hmvq_eq, ← hdq_eq]; exact htbl1_br.2.2.2.1)
          · have ht12 : 12 ≤ t' := by rcases hpair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
            have ht16 : t' ≤ 16 := by rcases hpair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
            exact domEdge7_sound hm t' aq_s bq_s hpair ht12 ht16
        · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
          exact tbl1_sound_6s hm t' aq_s bq_s hbq_s0 hba_s.1
            (by omega) (by omega) (by rw [← hmvq_eq, ← hdq_eq]; exact htbl1_br.2.2.2.1)
      rw [if_neg htbl1_br]
      by_cases hindom_q : inDomMod tdq xmq dq = true
      · rw [if_pos hindom_q]
        have hindom_act : inDomMod tdq_act (-aq_s) (-2 * aq_s - bq_s) = true := by
          rw [← hdq_eq, ← inDomMod_xm_mod, ← hxmq_mod]
          rcases hba_s.2 with hsame | ⟨htdq11, hge8⟩
          · rwa [← hsame]
          · rw [inDomMod_ge8 tdq_act _ _ (by omega), ← htdq11]; exact hindom_q
        have hih_q : ((vx + aq_s, vy + bq_s) ∈ gen (t0 + t')) ↔
            predDomMod tdq_act (-aq_s) ((t' : ℤ) - (-aq_s)) (-2 * aq_s - bq_s) = true :=
          ih t' ht'_lt aq_s bq_s hXq14 hbq_s0 hba_s.1 hindom_act
        by_cases hdt22 : 22 ≤ dt_arg
        · rw [if_pos hdt22]
          by_cases hsub22 : (decide (1 ≤ dlq ∧ 8 < mvq)) = true
          · rw [if_pos hsub22]
            refine ⟨fun _ => rfl, fun _ => ?_⟩
            rw [hsw_nb, hih_q]
            simp only [decide_eq_true_eq] at hsub22
            have h22_actual : 22 ≤ (t' : ℤ) - X := (hdt_mode.resolve_left (by omega)).2
            have hdlq_act1 : 1 ≤ (t' : ℤ) - (-aq_s) := by rw [hXq_eq]; dsimp only [dlq] at hsub22; omega
            rw [hxmq_mod, predDomMod_xm_mod, hdq_eq,
                predDomMod_ge1 tdq_act (-aq_s) ((t' : ℤ) - (-aq_s)) _ hdlq_act1]
            rcases hba_s.2 with hsame | ⟨htdq11, hge8⟩
            · rw [hsame]
            · rw [htdq11, predDomMod_ge8 tdq_act _ _ _ (by omega)]
          · rw [if_neg hsub22]
            exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
        · rw [if_neg hdt22]
          refine ⟨fun _ => rfl, fun _ => ?_⟩
          rw [hsw_nb, hih_q]
          have ht'Z : (t' : ℤ) - X = dt_arg := (hdt_mode.resolve_right (by omega)).2
          have hdlq_eq : dlq = (t' : ℤ) - (-aq_s) := by rw [hXq_eq]; dsimp only [dlq]; omega
          rw [hxmq_mod, predDomMod_xm_mod, hdq_eq, hdlq_eq]
          rcases hba_s.2 with hsame | ⟨htdq11, hge8⟩
          · rw [hsame]
          · rw [htdq11, predDomMod_ge8 tdq_act _ _ _ (by omega)]
      · rw [if_neg hindom_q]
        exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    set dl : ℤ := (u : ℤ) - X
    by_cases hneg_mv : 2 * dl + d < 0
    · rw [predDomMod_of_neg td X dl d hneg_mv]
      simp only [Bool.false_eq_true, iff_false]
      rcases hside with rfl | rfl
      · simp only [t0, vx, vy, if_true]
        exact upper_2s (by omega : 4 ≤ m) u a b (by omega)
          (by dsimp only [dl, X, d] at hneg_mv; omega) (by omega)
      · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
        exact upper_6s (by omega : 4 ≤ m) u a b (by omega)
          (by dsimp only [dl, X, d] at hneg_mv; omega) (by omega)
    let xm : ℕ := (X % 16).toNat
    have hxm16 : xm < 16 := by dsimp only [xm]; omega
    have hxmZ : (xm : ℤ) = X % 16 := Int.toNat_of_nonneg (Int.emod_nonneg X (by decide))
    have htd12 : td < 12 := by dsimp only [td]; omega
    have hcdp := all_range_of (all_range_of (all_range_of checkDomAll_ok htd12) hxm16)
      (i := (d + 8).toNat) (by omega)
    rw [hxmZ, show (((d + 8).toNat : ℤ) - 8) = d by omega] at hcdp
    unfold checkDomPoint at hcdp
    rw [inDomMod_xm_mod, if_neg (by rw [hdom]; decide)] at hcdp
    have hfilt_false : (decide (td < 11) && decide ((3 * (X % 16) - d + 1 + (td : ℤ)) % 16 ≠ 0 ∨ (1 + (td : ℤ) - d) % 3 = 0)) = false := by
      by_cases hlt11 : td < 11
      · have htdZ := htd_eq_of_lt hlt11
        have hs_mod16 : (2 * (2 : ℤ)^m) % 16 = 0 := by
          have : (2 : ℤ)^4 ∣ (2 : ℤ)^m := pow_dvd_pow 2 (by omega : 4 ≤ m)
          norm_num at this; omega
        have hs_mod3 : (2 * (2 : ℤ)^m) % 3 ≠ 0 := by
          have hcop : ∀ k : ℕ, (2 : ℤ)^k % 3 = 1 ∨ (2 : ℤ)^k % 3 = 2 := by
            intro k; induction k with
            | zero => left; decide
            | succ k ihk => rw [pow_succ]; omega
          rcases hcop m with h1 | h2 <;> omega
        rw [decide_eq_true hlt11, Bool.true_and]; apply decide_eq_false; omega
      · rw [decide_eq_false hlt11, Bool.false_and]
    rw [hfilt_false, if_neg (by decide)] at hcdp
    simp only [Bool.and_eq_true] at hcdp
    obtain ⟨⟨_, hokTbl1⟩, hokSteps⟩ := hcdp
    by_cases hmv8 : 2 * dl + d ≤ 8
    · let mv : ℕ := (2 * dl + d).toNat
      have hmv_lt9 : mv < 9 := by dsimp only [mv]; omega
      have hmv_eq : mv = (2 * (u : ℤ) - b).toNat := by dsimp only [mv, dl, X, d]; congr 1; ring
      have ht1 := all_range_of hokTbl1 hmv_lt9
      have hev : (((mv : ℤ) - d) % 2 != 0) = false := by
        have : ((mv : ℤ) - d) % 2 = 0 := by dsimp only [mv]; omega
        rw [this]; decide
      rw [if_neg (by rw [hev]; decide)] at ht1
      rw [beq_iff_eq, predDomMod_xm_mod, show ((mv : ℤ) - d) / 2 = dl by dsimp only [mv]; omega] at ht1
      have hum_eq : ((X % 16 + dl) % 16).toNat = u % 16 := by dsimp only [dl]; omega
      rw [hum_eq] at ht1
      rw [ht1, hmv_eq]
      have hdlo : dLo (2 * (u : ℤ) - b).toNat ≤ d := by
        rw [← hmv_eq]; unfold dLo; omega
      rcases hside with rfl | rfl
      · simp only [t0, vx, vy, if_true]
        exact tbl1_sound_2s hm u a b hab8 hb0 hba (by dsimp only [dl, X, d] at hneg_mv; omega)
          (by dsimp only [dl, X, d] at hmv8; omega) hdlo
      · simp only [t0, vx, vy, show (6 : ℕ) ≠ 2 by decide, if_false]
        exact tbl1_sound_6s hm u a b hb0 hba (by dsimp only [dl, X, d] at hneg_mv; omega)
          (by dsimp only [dl, X, d] at hmv8; omega) hdlo
    -- Step case: 8 < 2 * dl + d, so dl >= -1 and u = v + 1!
    have hdl_ge : -1 ≤ dl := by omega
    have hu1 : 1 ≤ u := by dsimp only [dl] at hdl_ge; omega
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    set dv_actual : ℤ := (v : ℤ) - X
    have hdl_succ : dl = dv_actual + 1 := by dsimp only [dl, dv_actual]; push_cast; ring
    let off : ℕ := min 25 (dl + 2).toNat
    have hoff26 : off < 26 := by dsimp only [off]; omega
    have hst_ok := all_range_of hokSteps hoff26
    set du : ℤ := (off : ℤ) - 2
    set dv : ℤ := du - 1
    have hdu_gt8 : ¬(2 * du + d ≤ 8) := by dsimp only [du, off]; omega
    rw [if_neg hdu_gt8] at hst_ok
    have hwu_eq : predDomMod td (X % 16) du d = predDomMod td X dl d := by
      rw [predDomMod_xm_mod]
      by_cases h23 : dl < 23
      · have : du = dl := by dsimp only [du, off]; omega
        rw [this]
      · rw [predDomMod_ge1 td X du d (by dsimp only [du, off]; omega),
            predDomMod_ge1 td X dl d (by omega)]
    have hwv_eq : predDomMod td (X % 16) dv d = predDomMod td X dv_actual d := by
      rw [predDomMod_xm_mod]
      by_cases h23 : dl < 23
      · have : dv = dv_actual := by dsimp only [dv, du, off]; omega
        rw [this]
      · rw [predDomMod_ge1 td X dv d (by dsimp only [dv, du, off]; omega),
            predDomMod_ge1 td X dv_actual d (by omega)]
    have hprev_self : ((vx + a, vy + b) ∈ gen (t0 + v)) ↔ predDomMod td X dv_actual d = true := by
      exact ih v (Nat.lt_succ_self v) a b hX14 hb0 hba hdom
    -- Now walk the branches of okSteps:
    by_cases hwv : predDomMod td (X % 16) dv d = true
    · rw [if_pos hwv, beq_iff_eq, hwu_eq] at hst_ok
      rw [hwv_eq] at hwv
      exact iff_of_true (KnightBits.gen_le (Nat.le_succ _) (hprev_self.mpr hwv)) hst_ok
    rw [if_neg hwv] at hst_ok
    simp only [Bool.not_eq_true] at hwv
    have hold_dead : (vx + a, vy + b) ∉ gen (t0 + v) := by
      rw [hprev_self, ← hwv_eq, hwv]; decide
    by_cases hpar_br : (decide (du < 23 ∧ (-d - du) % 2 ≠ 0)) = true
    · rw [if_pos hpar_br, beq_iff_eq, hwu_eq] at hst_ok
      simp only [decide_eq_true_eq] at hpar_br
      have hdu_dl : du = dl := by dsimp only [du, off] at hpar_br ⊢; omega
      rw [hst_ok, show t0 + (v + 1) = (t0 + v) + 1 by omega,
          mem_succ_iff_of_wrong_par (by
            have hev_t0 : (t0 : ℤ) % 2 = 0 := by
              rcases hside with rfl | rfl <;>
                simp only [t0, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;>
                push_cast <;> omega
            have hev_vxy : (vx + vy) % 2 = 0 := by
              rcases hside with rfl | rfl <;>
                simp only [vx, vy, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;> omega
            rw [hdu_dl] at hpar_br; dsimp only [dl, X, d] at hpar_br; push_cast; omega)]
      exact iff_of_false hold_dead (by decide)
    rw [if_neg hpar_br] at hst_ok
    set lkLim : ℤ := min dv 22
    set lkLen : ℕ := (lkLim + 6).toNat
    set locked := (List.range lkLen).any fun loff =>
      let dlk : ℤ := (loff : ℤ) - 6
      (domNbState td (X % 16) d dlk 1 2).2 || (domNbState td (X % 16) d dlk 2 1).2 ||
      (domNbState td (X % 16) d dlk (-1) 2).2 || (domNbState td (X % 16) d dlk (-2) 1).2 ||
      (domNbState td (X % 16) d dlk 1 (-2)).2 || (domNbState td (X % 16) d dlk 2 (-1)).2 ||
      (domNbState td (X % 16) d dlk (-1) (-2)).2 || (domNbState td (X % 16) d dlk (-2) (-1)).2
    by_cases hlocked : locked = true
    · rw [if_pos hlocked, beq_iff_eq, hwu_eq] at hst_ok
      rw [hst_ok, show t0 + (v + 1) = (t0 + v) + 1 by omega]
      simp only [Bool.false_eq_true, iff_false]
      obtain ⟨loff, hloff_lt, hlor⟩ := any_range_of hlocked
      dsimp only at hlor
      set dlk : ℤ := (loff : ℤ) - 6
      have hdlk_lt22 : dlk < 22 := by dsimp only [dlk, lkLen, lkLim] at hloff_lt ⊢; omega
      have hdlk_lt_dv : dlk < dv_actual := by
        dsimp only [dlk, lkLen, lkLim, dv, du, off] at hloff_lt ⊢; omega
      let tk : ℕ := (X + dlk).toNat
      have htkZ : (tk : ℤ) = X + dlk := Int.toNat_of_nonneg (by dsimp only [dlk]; omega)
      have htk_le : tk ≤ v - 1 := by dsimp only [dv_actual] at hdlk_lt_dv; omega
      have ht0_pos : 1 ≤ t0 + v := by
        rcases hside with rfl | rfl <;>
          simp only [t0, if_true, show (6 : ℕ) ≠ 2 by decide, if_false] <;>
          (have := Nat.pow_le_pow_right (by decide : 0 < 2) hm; omega)
      have kill_lk : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
          (domNbState td (X % 16) d dlk dx dy).2 = true →
          (vx + a, vy + b) ∉ gen ((t0 + v) + 1) := by
        intro dx dy hst_xy hlv_lk
        have hsnd := hnb_sound tk dlk dx dy (by omega) hst_xy (Or.inl ⟨hdlk_lt22, by omega⟩)
        have hmem_tk := (hsnd.2 (hsnd.1 hlv_lk)).mpr hlv_lk
        have hmem_vm1 : (vx + a + dx, vy + b + dy) ∈ gen ((t0 + v) - 1) :=
          KnightBits.gen_le (by omega : t0 + tk ≤ (t0 + v) - 1) hmem_tk
        apply step_dead_of_prev_nb ht0_pos hold_dead (qx := vx + a + dx) (qy := vy + b + dy) _ hmem_vm1
        rw [← KnightBits.adj, List.mem_toFinset, List.mem_map]
        refine ⟨(dx, dy), hst_xy, ?_⟩
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add]
      simp only [Bool.or_eq_true] at hlor
      rcases hlor with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact kill_lk 1 2 (by decide) h
      · exact kill_lk 2 1 (by decide) h
      · exact kill_lk (-1) 2 (by decide) h
      · exact kill_lk (-2) 1 (by decide) h
      · exact kill_lk 1 (-2) (by decide) h
      · exact kill_lk 2 (-1) (by decide) h
      · exact kill_lk (-1) (-2) (by decide) h
      · exact kill_lk (-2) (-1) (by decide) h
    rw [if_neg hlocked] at hst_ok
    have hdv_mode : (dv < 22 ∧ (v : ℤ) - X = dv) ∨ (dv = 22 ∧ 22 ≤ (v : ℤ) - X) := by
      dsimp only [dv, du, off]; omega
    have hs0 := hnb_sound v dv 1 2 (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs1 := hnb_sound v dv 2 1 (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs2 := hnb_sound v dv (-1) 2 (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs3 := hnb_sound v dv (-2) 1 (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs4 := hnb_sound v dv 1 (-2) (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs5 := hnb_sound v dv 2 (-1) (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs6 := hnb_sound v dv (-1) (-2) (Nat.lt_succ_self v) (by decide) hdv_mode
    have hs7 := hnb_sound v dv (-2) (-1) (Nat.lt_succ_self v) (by decide) hdv_mode
    set s0 := domNbState td (X % 16) d dv 1 2
    set s1 := domNbState td (X % 16) d dv 2 1
    set s2 := domNbState td (X % 16) d dv (-1) 2
    set s3 := domNbState td (X % 16) d dv (-2) 1
    set s4 := domNbState td (X % 16) d dv 1 (-2)
    set s5 := domNbState td (X % 16) d dv 2 (-1)
    set s6 := domNbState td (X % 16) d dv (-1) (-2)
    set s7 := domNbState td (X % 16) d dv (-2) (-1)
    set lc := (s0.1 && s0.2).toNat + (s1.1 && s1.2).toNat + (s2.1 && s2.2).toNat + (s3.1 && s3.2).toNat +
              (s4.1 && s4.2).toNat + (s5.1 && s5.2).toNat + (s6.1 && s6.2).toNat + (s7.1 && s7.2).toNat
    by_cases hlc2 : 2 ≤ lc
    · rw [if_pos hlc2, beq_iff_eq, hwu_eq] at hst_ok
      rw [hst_ok, show t0 + (v + 1) = (t0 + v) + 1 by omega]
      simp only [Bool.false_eq_true, iff_false]
      exact step_dead_of_nb_ge2 hold_dead
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs0.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs1.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs2.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs3.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs4.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs5.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs6.2 h.1).mpr h.2)
        (fun h => by simp only [Bool.and_eq_true] at h; exact (hs7.2 h.1).mpr h.2)
        hlc2
    rw [if_neg hlc2] at hst_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hst_ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, hwu_val⟩ := hst_ok
    rw [hwu_eq] at hwu_val
    rw [hwu_val, show t0 + (v + 1) = (t0 + v) + 1 by omega]
    have hlc_simp : lc = s0.2.toNat + s1.2.toNat + s2.2.toNat + s3.2.toNat +
                         s4.2.toNat + s5.2.toNat + s6.2.toNat + s7.2.toNat := by
      dsimp only [lc]; rw [k0, k1, k2, k3, k4, k5, k6, k7]; simp
    rw [hlc_simp]
    exact step_iff_of_nb_eq hold_dead
      (hs0.2 k0) (hs1.2 k1) (hs2.2 k2) (hs3.2 k3) (hs4.2 k4) (hs5.2 k5) (hs6.2 k6) (hs7.2 k7)

private lemma extract_sectorEdge (l2 gn2 l6 gn6 : ℕ)
    (hse : checkSectorEdgesN l2 gn2 l6 gn6 = true)
    (a b dx dy : ℤ) (ha1 : -17 ≤ a) (ha2 : a ≤ 14) (hb0 : 0 ≤ b) (hb38 : b ≤ 38)
    (hV : inVGenBool a b = true) (hst : (dx, dy) ∈ steps)
    (hVq : ¬(inVGenBool (a + dx) (b + dy) = true))
    (hrb : ¬(12 < 2 * (a + dx) - (b + dy) ∧ 6 ≤ b + dy))
    (hXq14 : ¬(14 ≤ -(a + dx))) :
    gnSettledEq l2 gn2 l6 gn6 a b = true ∨ gnSettledEq l2 gn2 l6 gn6 (a + dx) (b + dy) = true := by
  have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
              (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
    simpa [steps] using hst
  have hse1 := all_range_of (all_range_of hse (i := (a + 17).toNat) (by omega)) (i := b.toNat) (by omega)
  dsimp only at hse1
  rw [show (((a + 17).toNat : ℤ) - 17) = a by omega,
      show ((b.toNat : ℕ) : ℤ) = b by omega,
      if_neg (by rw [hV]; decide)] at hse1
  simp only [Bool.and_eq_true] at hse1
  have hedge : checkSectorEdgeOneN l2 gn2 l6 gn6 a b dx dy = true := by
    rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hse1.1.1.1.1.1.1.1
    · exact hse1.1.1.1.1.1.1.2
    · exact hse1.1.1.1.1.1.2
    · exact hse1.1.1.1.1.2
    · exact hse1.1.1.1.2
    · exact hse1.1.1.2
    · exact hse1.1.2
    · exact hse1.2
  unfold checkSectorEdgeOneN at hedge
  dsimp only at hedge
  simp only [Bool.not_eq_true] at hVq
  rw [hVq, if_neg (by decide),
      if_neg (by rw [decide_eq_false hrb]; decide),
      if_neg (by rw [decide_eq_false (fun h => hXq14 h.1)]; decide)] at hedge
  exact Bool.or_eq_true_iff.mp hedge

theorem sector_transfer {m : ℕ} (hm : 5 ≤ m) (u : ℕ) (hu : u ≤ 2^m) (a b : ℤ)
    (hV : inVGenBool a b = true) (hba : b < 2 * (2 : ℤ)^m + a) :
    let s := (2 : ℤ)^m
    ((4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + u)) ↔
      ((10 * s + a, 8 * s + b) ∈ gen (6 * 2^m + u)) := by
  have hs32 : (32 : ℤ) ≤ (2 : ℤ)^m := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  induction u generalizing a b with
  | zero =>
    intro s
    have hs_def : s = (2 : ℤ)^m := rfl
    unfold inVGenBool at hV
    rw [decide_eq_true_eq] at hV
    obtain ⟨hb0, h2ab, h2ab12, hcut⟩ := hV
    simp only [Nat.add_zero]
    by_cases hb_pos : 0 < b
    · refine iff_of_false
        (upper_2s (by omega : 4 ≤ m) 0 a b (by omega) (by omega) (by omega))
        (upper_6s (by omega : 4 ≤ m) 0 a b (by omega) (by omega) (by omega))
    · have hb_eq : b = 0 := by omega
      subst hb_eq
      by_cases ha_eq : a = 0
      · subst ha_eq
        simp only [add_zero]
        exact iff_of_true ((zero_2s_sum0 0 0 rfl (by omega) (by omega)).mpr ⟨rfl, rfl⟩)
          zero_6s_live
      · have ha_pos : 0 < a := by omega
        have hcast2 : ((2 * 2^m : ℕ) : ℤ) = 2 * s := by push_cast; rfl
        have hcast6 : ((6 * 2^m : ℕ) : ℤ) = 6 * s := by push_cast; ring
        refine iff_of_false
          (fun hm2 => by have := KnightBits.sum_bound hm2; rw [hcast2] at this; dsimp only at this; omega)
          (fun hm6 => by have := KnightBits.sum_bound hm6; rw [hcast6] at this; dsimp only at this; omega)
  | succ v ih =>
    intro s
    have hs_def : s = (2 : ℤ)^m := rfl
    by_cases hself_set : gSettledEq grid2List grid6List a b = true
    · exact gSettledEq_sound hm (v + 1) a b hself_set
    have hV_prop := hV
    unfold inVGenBool at hV_prop
    rw [decide_eq_true_eq] at hV_prop
    obtain ⟨hb0, h2ab, h2ab12, hcut⟩ := hV_prop
    have hold := ih (by omega) a b hV hba
    dsimp only at hold
    by_cases hlive_v : (4 * s + a, 2 * s + b) ∈ gen (2 * 2^m + v)
    · exact iff_of_true (KnightBits.gen_le (by omega) hlive_v)
        (KnightBits.gen_le (by omega) (hold.mp hlive_v))
    have hdead2 : (4 * s + a, 2 * s + b) ∉ gen (2 * 2^m + v) := hlive_v
    have hdead6 : (10 * s + a, 8 * s + b) ∉ gen (6 * 2^m + v) := fun h6 => hdead2 (hold.mpr h6)
    have hnb_eq : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
        (((4 * s + a + dx, 2 * s + b + dy) ∈ gen (2 * 2^m + v)) ↔
          ((10 * s + a + dx, 8 * s + b + dy) ∈ gen (6 * 2^m + v))) := by
      intro dx dy hst
      have hst' : (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 2) ∨ (dx = -2 ∧ dy = 1) ∨
                  (dx = 1 ∧ dy = -2) ∨ (dx = 2 ∧ dy = -1) ∨ (dx = -1 ∧ dy = -2) ∨ (dx = -2 ∧ dy = -1) := by
        simpa [steps] using hst
      let aq := a + dx
      let bq := b + dy
      rw [show (4 * s + a + dx, 2 * s + b + dy) = (4 * s + aq, 2 * s + bq) by
            ext <;> dsimp only [aq, bq] <;> ring,
          show (10 * s + a + dx, 8 * s + b + dy) = (10 * s + aq, 8 * s + bq) by
            ext <;> dsimp only [aq, bq] <;> ring]
      by_cases hdiag_q : bq - aq = 2 * s
      · refine iff_of_false ?_ ?_
        · rw [show 4 * s + aq = 2 * s + bq by omega]
          exact diagonal_dark _ (2 * s + bq) (by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega)
        · rw [show 10 * s + aq = 8 * s + bq by omega]
          exact diagonal_dark _ (8 * s + bq) (by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega)
      by_cases hrefl_q : 2 * s < bq - aq
      · let aq' := bq - 2 * s
        let bq' := aq + 2 * s
        rw [← gen_sw _ (4 * s + aq) (2 * s + bq),
            ← gen_sw _ (10 * s + aq) (8 * s + bq),
            show (2 * s + bq, 4 * s + aq) = (4 * s + aq', 2 * s + bq') by ext <;> dsimp only [aq', bq'] <;> ring,
            show (8 * s + bq, 10 * s + aq) = (10 * s + aq', 8 * s + bq') by ext <;> dsimp only [aq', bq'] <;> ring]
        have hba' : bq' < 2 * s + aq' := by dsimp only [aq', bq']; omega
        have hbq13' : 13 ≤ bq' := by
          dsimp only [bq', aq, bq] at hrefl_q ⊢
          rcases hst' with h|h|h|h|h|h|h|h <;> omega
        by_cases hhi12' : 2 * aq' - bq' ≤ 12
        · by_cases h2ab' : 0 ≤ 2 * aq' + bq'
          · have hV' : inVGenBool aq' bq' = true := by
              unfold inVGenBool; exact decide_eq_true ⟨by omega, h2ab', hhi12', Or.inl hbq13'⟩
            exact ih (by omega) aq' bq' hV' hba'
          · have hd'_range : 0 ≤ -2 * aq' - bq' ∧ -2 * aq' - bq' ≤ 5 := by
              dsimp only [aq', bq', aq, bq] at hrefl_q h2ab' ⊢
              rcases hst' with h|h|h|h|h|h|h|h <;> omega
            have hXq14' : 14 ≤ -aq' := by
              dsimp only [aq', bq', aq, bq] at hrefl_q h2ab' ⊢
              rcases hst' with h|h|h|h|h|h|h|h <;> omega
            have hindom' : inDomMod (min 11 (2 * s - 1 - (bq' - aq')).toNat) (-aq') (-2 * aq' - bq') = true :=
              inDomMod_of_0_5 _ _ _ hd'_range
            have hd2 := dom_sound hm 2 (Or.inl rfl) v aq' bq' hXq14' (by omega) (by omega) hindom'
            have hd6 := dom_sound hm 6 (Or.inr rfl) v aq' bq' hXq14' (by omega) (by omega) hindom'
            simp only [if_true, show (6 : ℕ) ≠ 2 by decide, if_false] at hd2 hd6
            exact hd2.trans hd6.symm
        · exact right_bridge_2s hm (by omega : v < 2^m) (by omega : 6 ≤ bq') (by omega : 0 ≤ 2 * aq' - bq')
            (by dsimp only [aq', bq', aq, bq] at hrefl_q ⊢; rcases hst' with h|h|h|h|h|h|h|h <;> omega)
      have hba_q : bq - aq < 2 * s := by omega
      by_cases hVq : inVGenBool aq bq = true
      · exact ih (by omega) aq bq hVq (by omega)
      by_cases hrb : 12 < 2 * aq - bq ∧ 6 ≤ bq
      · exact right_bridge_2s hm (by omega : v < 2^m) hrb.2 (by omega)
          (by dsimp only [aq, bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega)
      by_cases hXq14 : 14 ≤ -aq
      · have hb24 : 24 ≤ b := by dsimp only [aq] at hXq14; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have hbq13 : 13 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have h2aq_neg : ¬(0 ≤ 2 * aq + bq) := by
          intro hpos
          have htrue : inVGenBool aq bq = true := by
            unfold inVGenBool; exact decide_eq_true ⟨by omega, hpos, by omega, Or.inl hbq13⟩
          exact hVq htrue
        have hdq_range : 0 ≤ -2 * aq - bq ∧ -2 * aq - bq ≤ 5 := by
          dsimp only [aq, bq] at h2aq_neg ⊢; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have hindom_q : inDomMod (min 11 (2 * s - 1 - (bq - aq)).toNat) (-aq) (-2 * aq - bq) = true :=
          inDomMod_of_0_5 _ _ _ hdq_range
        have hd2 := dom_sound hm 2 (Or.inl rfl) v aq bq hXq14 (by omega) hba_q hindom_q
        have hd6 := dom_sound hm 6 (Or.inr rfl) v aq bq hXq14 (by omega) hba_q hindom_q
        simp only [if_true, show (6 : ℕ) ≠ 2 by decide, if_false] at hd2 hd6
        exact hd2.trans hd6.symm
      -- Remaining finite box: -17 <= a <= 14 and 0 <= b <= 38!
      have ha_box : -17 ≤ a ∧ a ≤ 14 := by
        dsimp only [aq, bq] at hXq14 hrb hVq
        refine ⟨by rcases hst' with h|h|h|h|h|h|h|h <;> omega, ?_⟩
        by_contra ha15
        have hb18 : 18 ≤ b := by omega
        have hbq16 : 16 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have h2aq_pos : 0 ≤ 2 * aq + bq := by dsimp only [aq, bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have hle12 : 2 * aq - bq ≤ 12 := by omega
        have htrue : inVGenBool aq bq = true := by
          unfold inVGenBool; exact decide_eq_true ⟨by omega, h2aq_pos, hle12, Or.inl (by omega)⟩
        exact hVq htrue
      have hb_box : b ≤ 38 := by
        by_contra hb39
        have hbq37 : 37 ≤ bq := by dsimp only [bq]; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have hle12 : 2 * aq - bq ≤ 12 := by dsimp only [aq] at hXq14 ⊢; rcases hst' with h|h|h|h|h|h|h|h <;> omega
        have hpos : 0 ≤ 2 * aq + bq := by dsimp only [aq] at hXq14 ⊢; omega
        have htrue : inVGenBool aq bq = true := by
          unfold inVGenBool; exact decide_eq_true ⟨by omega, hpos, hle12, Or.inl (by omega)⟩
        exact hVq htrue
      have hedge := extract_sectorEdge
        grid2List.length (packGridNat grid2List) grid6List.length (packGridNat grid6List)
        checkSectorEdges_ok a b dx dy ha_box.1 ha_box.2 hb0 hb_box hV hst hVq hrb hXq14
      rcases hedge with hsa | hsq
      · exact (hself_set hsa).elim
      · exact gSettledEq_sound hm v aq bq hsq
    have hal : ∀ dx dy : ℤ, (dx, dy) ∈ steps →
        KnightPacked.alive (2 * 2^m + v) (4 * s + a + dx, 2 * s + b + dy) =
        KnightPacked.alive (6 * 2^m + v) (10 * s + a + dx, 8 * s + b + dy) := by
      intro dx dy hst
      apply Bool.eq_iff_iff.mpr
      simpa only [KnightPacked.alive, decide_eq_true_eq] using hnb_eq dx dy hst
    rw [show 2 * 2^m + (v + 1) = (2 * 2^m + v) + 1 by omega,
        show 6 * 2^m + (v + 1) = (6 * 2^m + v) + 1 by omega,
        KnightBits.birth_iff, or_iff_right hdead2,
        KnightBits.birth_iff, or_iff_right hdead6,
        KnightPacked.nbCount, KnightPacked.nbCount]
    simp only [sub_eq_add_neg]
    rw [hal 1 2 (by decide), hal 2 1 (by decide), hal (-1) 2 (by decide), hal (-2) 1 (by decide),
        hal 1 (-2) (by decide), hal 2 (-1) (by decide), hal (-1) (-2) (by decide), hal (-2) (-1) (by decide)]

theorem leaf9_proof :
    ∀ m : ℕ, 5 ≤ m →
      let s := (2 : ℤ)^m
      ∀ a b : ℤ, b < 2 * s + a → 0 ≤ b → 0 ≤ 2 * a + b → 2 * a - b ≤ 12 →
        (2 * a < b ∨ b < 4) → (13 ≤ b ∨ 0 < a ∨ 2 * a + b = 0) →
        (4 * s + a, 2 * s + b) ∈ gen (3 * 2^m) → (10 * s + a, 8 * s + b) ∈ gen (7 * 2^m) := by
  intro m hm s a b hba hb0 h2ab h2ab12 _ hcut hmem
  have hV : inVGenBool a b = true := by
    unfold inVGenBool; exact decide_eq_true ⟨hb0, h2ab, h2ab12, hcut⟩
  have htr := sector_transfer hm (2^m) le_rfl a b hV hba
  dsimp only at htr
  rw [show 2 * 2^m + 2^m = 3 * 2^m by omega,
      show 6 * 2^m + 2^m = 7 * 2^m by omega] at htr
  exact htr.mp hmem

theorem leaf8_proof :
    ∀ m : ℕ, 5 ≤ m →
      let s := (2 : ℤ)^m
      ∀ x y : ℤ, 7 * s ≤ x + y → x + y ≤ 7 * s + 2 → y < x → 2 * x - y < 6 * s →
        (x + 6 * s, y + 6 * s) ∈ gen (7 * 2^m) → (x, y) ∈ gen (3 * 2^m) := by
  intro m hm s x y h1 h2 h3 h4 hmem
  have hs32 : (32 : ℤ) ≤ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  let a := x - 4 * s
  let b := y - 2 * s
  have hV : inVGenBool a b = true := by
    unfold inVGenBool
    exact decide_eq_true ⟨by dsimp only [a, b]; omega, by dsimp only [a, b]; omega,
      by dsimp only [a, b]; omega, Or.inl (by dsimp only [a, b]; omega)⟩
  have htr := sector_transfer hm (2^m) le_rfl a b hV (by dsimp only [a, b]; omega)
  dsimp only at htr
  rw [show 2 * 2^m + 2^m = 3 * 2^m by omega,
      show 6 * 2^m + 2^m = 7 * 2^m by omega,
      show (4 * s + a, 2 * s + b) = (x, y) by ext <;> dsimp only [a, b] <;> ring,
      show (10 * s + a, 8 * s + b) = (x + 6 * s, y + 6 * s) by ext <;> dsimp only [a, b] <;> ring] at htr
  exact htr.mpr hmem

end KnightSectorProofs


theorem omaChildProof1 : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  KnightSectorProofs.leaf9_proof

end

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
