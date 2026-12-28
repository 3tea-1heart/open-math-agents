import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897

open Finset OMA.S_oeis_a322051

private def sqBit (x y : ℤ) : ℕ := (131328 + 512*x + y).toNat

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

private def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 514) (u >>> 1025) (u <<< 510) (u <<< 1023)
    (u >>> 510) (u >>> 1023) (u <<< 514) (u <<< 1025)

private def packed : ℕ → ℕ
  | 0 => 1 <<< 131328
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
private lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 256 ∧ -x + 2*n ≤ 256)
    (hy : y + 2*n ≤ 256 ∧ -y + 2*n ≤ 256) :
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
    have w0 : (packed n >>> 514).testBit (sqBit x y) = alive n (x + 1, y + 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w0]
    have w1 : (packed n >>> 1025).testBit (sqBit x y) = alive n (x + 2, y + 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w1]
    have w2 : (packed n <<< 510).testBit (sqBit x y) = alive n (x - 1, y + 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w2]
    have w3 : (packed n <<< 1023).testBit (sqBit x y) = alive n (x - 2, y + 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w3]
    have w4 : (packed n >>> 510).testBit (sqBit x y) = alive n (x + 1, y - 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w4]
    have w5 : (packed n >>> 1023).testBit (sqBit x y) = alive n (x + 2, y - 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w5]
    have w6 : (packed n <<< 514).testBit (sqBit x y) = alive n (x - 1, y - 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w6]
    have w7 : (packed n <<< 1025).testBit (sqBit x y) = alive n (x - 2, y - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit; omega
    rw [w7]
    rw [show alive (n + 1) (x, y) = true ↔ (x, y) ∈ gen (n + 1) by simp [alive],
      ruleStep, nbCount]
    simp [alive]

private def anc48List : List (ℤ × ℤ) :=
  [(56, 48), (57, 46), (57, 50), (58, 44), (58, 49), (58, 52), (58, 55),
   (59, 42), (59, 54), (60, 40), (60, 50), (60, 53), (60, 56), (61, 38),
   (61, 52), (62, 36), (62, 51), (63, 34), (64, 32), (65, 34), (65, 48),
   (66, 33), (66, 36), (66, 44), (66, 46), (66, 47), (67, 38), (67, 42),
   (67, 44), (67, 46), (68, 34), (68, 40), (68, 46), (69, 42), (69, 44),
   (70, 35), (70, 41), (70, 43), (70, 44), (70, 47), (71, 42), (71, 46),
   (72, 36), (72, 41), (72, 42), (72, 48), (73, 38), (73, 40), (74, 40)]

private def zone48Box : List (ℤ × ℤ) :=
  ((List.range 17).flatMap fun i =>
    (List.range 19).map fun j => (((57 + i : ℕ) : ℤ), ((39 + j : ℕ) : ℤ))).filter
    fun z => decide (112 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ 114 ∧ z.2 < z.1 ∧ 2*z.1 - z.2 ≤ 106)

private def sectorOk (p : ℤ × ℤ) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 ≤ 80 ∧ 0 ≤ p.2 ∧ p.2 ≤ 80 ∧ p.2 < p.1 ∧
    0 ≤ p.2 - 32 ∧ 0 ≤ 2*(p.1 - 64) + (p.2 - 32) ∧ 2*(p.1 - 64) - (p.2 - 32) ≤ 12 ∧
    (13 ≤ p.2 - 32 ∨ 0 < p.1 - 64 ∨ 2*(p.1 - 64) + (p.2 - 32) = 0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma zone48_covered :
    (let b := packed (3 * 2^4)
     zone48Box.all fun z => !b.testBit (sqBit z.1 z.2) || decide (z ∈ anc48List)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma anc48_valid :
    (let b := packed (3 * 2^4)
     anc48List.all fun p => b.testBit (sqBit p.1 p.2) && sectorOk p) = true := by
  decide +kernel

private lemma anc48_edge_bound :
    let F := anc48List.toFinset
    F.card ≤ ((F ×ˢ F).filter fun e =>
      e.1.1 + e.1.2 < e.2.1 + e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1 := by
  decide +kernel

private lemma cert48 (k : ℕ) (hk : k = 48)
    (hzc : (zone48Box.all fun z => !(packed k).testBit (sqBit z.1 z.2) || decide (z ∈ anc48List)) = true)
    (hav : (anc48List.all fun p => (packed k).testBit (sqBit p.1 p.2) && sectorOk p) = true) :
    let s := (2:ℤ)^4
    ∃ F : Finset (ℤ × ℤ), (4*s, 2*s) ∈ F ∧
      (∀ z : ℤ × ℤ, 7*s ≤ z.1 + z.2 → z.1 + z.2 ≤ 7*s + 2 →
        z.2 < z.1 → 2*z.1 - z.2 ≤ 6*s + 10 → z ∈ gen k → z ∈ F) ∧
      (∀ p ∈ F, p ∈ gen k ∧ p.2 < p.1 ∧
        let a := p.1 - 4*s
        let b := p.2 - 2*s
        0 ≤ b ∧ 0 ≤ 2*a + b ∧ 2*a - b ≤ 12 ∧ (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0)) ∧
      F.card ≤ ((F ×ˢ F).filter fun e =>
        e.1.1 + e.1.2 < e.2.1 + e.2.2 ∧ e.2 ∈ nbrs e.1).card + 1 := by
  dsimp only
  have hs4 : (2 : ℤ)^4 = 16 := by norm_num
  refine ⟨anc48List.toFinset, by decide, ?_, ?_, anc48_edge_bound⟩
  · intro z hl hr hlt htop hit
    rw [hs4] at hl hr htop
    have hbox : z ∈ zone48Box := by
      unfold zone48Box
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨List.mem_flatMap.mpr ⟨(z.1 - 57).toNat, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨(z.2 - 39).toNat, List.mem_range.mpr (by omega), ?_⟩⟩,
        by omega, by omega, hlt, by omega⟩
      apply Prod.ext <;> dsimp only <;> omega
    have hcov := List.all_eq_true.mp hzc z hbox
    have htb : (packed k).testBit (sqBit z.1 z.2) = true := by
      rw [readPacked k z.1 z.2 (by omega) (by omega)]
      exact decide_eq_true hit
    rw [htb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcov
    exact List.mem_toFinset.mpr hcov
  · intro p hp
    have hp_mem : p ∈ anc48List := List.mem_toFinset.mp hp
    have hv := List.all_eq_true.mp hav p hp_mem
    rw [Bool.and_eq_true] at hv
    obtain ⟨htb, hsec⟩ := hv
    unfold sectorOk at hsec
    rw [decide_eq_true_eq] at hsec
    have hlive : p ∈ gen k := by
      have hrp := readPacked k p.1 p.2 (by omega) (by omega)
      rw [htb] at hrp
      exact of_decide_eq_true hrp.symm
    rw [hs4]
    exact ⟨hlive, hsec.2.2.2.2⟩

theorem OMA.solution :
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 :=
  cert48 (3 * 2^4) rfl zone48_covered anc48_valid
