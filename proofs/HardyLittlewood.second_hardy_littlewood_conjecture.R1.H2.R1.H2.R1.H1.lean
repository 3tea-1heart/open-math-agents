import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_HL452

open scoped Nat.Prime

-- Repeated periods with a zero at the multiples of p.
private def tile (p : ℕ) : ℕ → ℕ
  | 0 => (2 ^ p - 1) ^^^ 1
  | k + 1 => tile p k ||| (tile p k <<< (p * 2 ^ k))

-- Bit r of each word contributes one binary digit of the count for shift r.
-- The first word contains the low digits. Carry bits move up one word.
private def inc (c : ℕ) : List ℕ → List ℕ
  | [] => if c = 0 then [] else [c]
  | a :: as => (a ^^^ c) :: inc (a &&& c) as

-- The carry marks shifts whose digits so far exceed the low digits of n.
private def gtMask : List ℕ → ℕ → ℕ → ℕ
  | [], n, c => if n = 0 then c else 0
  | a :: as, n, c => gtMask as (n / 2) (if n % 2 = 0 then a ||| c else a &&& c)

-- Split the period at 30. The other five primes have product 323323.
private def big : ℕ :=
  tile 7 16 &&& tile 11 15 &&& tile 13 15 &&& tile 17 15 &&& tile 19 15

private abbrev keep (s j : ℕ) : Prop :=
  (s+j) % 2 ≠ 0 ∧ (s+j) % 3 ≠ 0 ∧ (s+j) % 5 ≠ 0

private def advance (s j : ℕ) (a : List ℕ) : List ℕ :=
  if keep s j then inc (big >>> j) a else a

private def pr (j : ℕ) : Bool :=
  if j ≤ 19 then decide j.Prime else
  decide (j % 2 ≠ 0 ∧ j % 3 ≠ 0 ∧ j % 5 ≠ 0 ∧ j % 7 ≠ 0 ∧
    j % 11 ≠ 0 ∧ j % 13 ≠ 0 ∧ j % 17 ≠ 0 ∧ j % 19 ≠ 0)

-- Test the last length on each plateau of the prime count.
private def scan (w i n : ℕ) (a : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let j := i + 1
    let b := advance w j a
    let m := n + if pr j then 1 else 0
    (decide (j < 2) || (!(pr (j+1)) && decide (0 < k)) ||
      decide (gtMask b m 0 = 0)) && scan w j m b k

private def val (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (a.testBit r).toNat + 2 * val r as

private theorem val_inc (r c : ℕ) (as : List ℕ) :
    val r (inc c as) = val r as + (c.testBit r).toNat := by
  induction as generalizing c with
  | nil =>
    by_cases h : c = 0
    · simp [h, inc, val]
    · simp [h, inc, val]
  | cons a as ih =>
    simp only [inc, val, ih, Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit r <;> cases c.testBit r <;> simp <;> omega

private theorem gt_spec (r : ℕ) (as : List ℕ) (n c : ℕ) :
    (gtMask as n c).testBit r = false ↔ val r as + (c.testBit r).toNat ≤ n := by
  induction as generalizing n c with
  | nil =>
    by_cases h : n = 0
    · simp [h, gtMask, val]
    · simp [h, gtMask, val]
      cases c.testBit r <;> simp
      omega
  | cons a as ih =>
    rw [gtMask, ih, val]
    split
    all_goals
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases a.testBit r <;> cases c.testBit r <;> simp <;> omega

private theorem tile_ok (p k j : ℕ) (hj : j < p * 2 ^ k) (hd : ¬ p ∣ j) :
    (tile p k).testBit j = true := by
  induction k generalizing j with
  | zero =>
    have hn : j ≠ 0 := by intro h; exact hd (by simp [h])
    simp only [pow_zero, mul_one] at hj
    have hz : (1 : ℕ).testBit j = false := by
      simpa using (Nat.testBit_two_pow_of_ne (n := 0) (m := j) (Ne.symm hn))
    simp [tile, hz, hj]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hj
    rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases h : j < p * 2 ^ k
    · exact .inl (ih j h hd)
    · right
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by omega), ih _ (by omega) ?_⟩
      intro he
      have hsum := dvd_add he (dvd_mul_right p (2 ^ k))
      rw [Nat.sub_add_cancel (by omega)] at hsum
      exact hd hsum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem pr_ok : ∀ j : Fin 454, pr j.val = decide j.val.Prime := by decide +kernel

private theorem keep_ok (y j : ℕ) (hy : 27 ≤ y) (hp : (y+j).Prime) :
    keep (y % 30) j := by
  have h (p : ℕ) (h₁ : 2 ≤ p) (h₂ : p ≤ 5) : ¬ p ∣ y + j := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd p hd with h | h <;> omega
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  unfold keep
  omega

private theorem big_ok (y j : ℕ) (hy : 27 ≤ y) (hj : j ≤ 452) (hp : (y+j).Prime) :
    big.testBit (j + y % 323323) = true := by
  have h (p : ℕ) (h₁ : 2 ≤ p) (h₂ : p ≤ 19) : ¬ p ∣ y + j := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd p hd with h | h <;> omega
  have hr := Nat.mod_lt y (by decide : 0 < 323323)
  have hb : j + y % 323323 < 324000 := by omega
  simp only [big, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply tile_ok _ _ _ (by norm_num; omega)
    have := h 7 (by decide) (by decide)
    omega
  · apply tile_ok _ _ _ (by norm_num; omega)
    have := h 11 (by decide) (by decide)
    omega
  · apply tile_ok _ _ _ (by norm_num; omega)
    have := h 13 (by decide) (by decide)
    omega
  · apply tile_ok _ _ _ (by norm_num; omega)
    have := h 17 (by decide) (by decide)
    omega
  · apply tile_ok _ _ _ (by norm_num; omega)
    have := h 19 (by decide) (by decide)
    omega

private theorem scan_sound (y : ℕ) (hy : 27 ≤ y) (k i : ℕ) (a : List ℕ)
    (hi : i + k = 452)
    (ha : π (y+i) ≤ π y + val (y % 323323) a)
    (hs : scan (y % 30) i (π i) a k = true)
    (x : ℕ) (hx : 2 ≤ x) (hix : i < x) (hmax : x ≤ 452) :
    π (y+x) ≤ π y + π x := by
  induction k generalizing i a x with
  | zero => omega
  | succ k ih =>
    let b := advance (y % 30) (i+1) a
    have hb : π (y+(i+1)) ≤ π y + val (y % 323323) b := by
      have step : π (y+(i+1)) = π (y+i) + (if (y+(i+1)).Prime then 1 else 0) :=
        Nat.count_succ _ _
      rw [step]
      unfold b advance
      by_cases hp : (y+(i+1)).Prime
      · rw [if_pos hp, if_pos (keep_ok y _ hy hp), val_inc, Nat.testBit_shiftRight,
            big_ok y _ hy (by omega) hp]
        simp
        omega
      · rw [if_neg hp]
        split
        · rw [val_inc]
          omega
        · omega
    have hm : π i + (if pr (i+1) then 1 else 0) = π (i+1) := by
      simp only [show pr (i+1) = decide (i+1).Prime from pr_ok ⟨_, by omega⟩, decide_eq_true_eq]
      exact (Nat.count_succ _ _).symm
    rw [scan, hm, Bool.and_eq_true] at hs
    have nextStep := ih (i+1) b (by omega) hb hs.2
    by_cases hl : i+1 < x
    · exact nextStep x hx hl hmax
    have he : x = i+1 := by omega
    subst x
    have hc := hs.1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    rcases hc with (hlt | ⟨hn,hk⟩) | hg
    · omega
    · rw [show pr (i+1+1) = decide (i+1+1).Prime from pr_ok ⟨_, by omega⟩,
          decide_eq_false_iff_not] at hn
      have hnext := nextStep (i+1+1) (by omega) (by omega) (by omega)
      have heq : π (i+1+1) = π (i+1) + (if (i+1+1).Prime then 1 else 0) :=
        Nat.count_succ _ _
      rw [if_neg hn] at heq
      have hmono := Nat.monotone_primeCounting (show y+(i+1) ≤ y+(i+1+1) by omega)
      omega
    · have heq : gtMask b (π (i+1)) 0 = 0 := hg
      have hv := (gt_spec (y % 323323) b (π (i+1)) 0).mp (by rw [heq]; simp)
      simp at hv
      omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part0 : scan 0 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part6 : scan 6 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part10 : scan 10 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part12 : scan 12 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part16 : scan 16 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part18 : scan 18 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part22 : scan 22 0 0 [] 452 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem part28 : scan 28 0 0 [] 452 = true := by decide +kernel

private theorem parts (t : ℕ) (ht : t < 30) (hs : keep t 1) :
    scan t 0 0 [] 452 = true := by
  have h : t = 0 ∨ t = 6 ∨ t = 10 ∨ t = 12 ∨ t = 16 ∨ t = 18 ∨ t = 22 ∨ t = 28 := by
    revert hs
    interval_cases t <;> decide +kernel
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0
  · exact part6
  · exact part10
  · exact part12
  · exact part16
  · exact part18
  · exact part22
  · exact part28

-- If the first position is composite, drop it before applying the sieve.
theorem bounded : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hmax hy
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hp : (y+1).Prime
    · refine scan_sound y hy 452 0 [] rfl (by simp [val]) ?_ x hx (by omega) hmax
      rw [Nat.primeCounting_zero]
      exact parts (y % 30) (Nat.mod_lt _ (by decide)) (keep_ok y 1 hy hp)
    · have hstep : π (y+1) = π y + (if (y+1).Prime then 1 else 0) := Nat.count_succ _ _
      rw [if_neg hp] at hstep
      by_cases h2 : x = 2
      · subst x
        have htwo : π 2 = 1 := by decide +kernel
        have he : π (y+2) = π (y+1) + (if (y+2).Prime then 1 else 0) := Nat.count_succ _ _
        split at he <;> omega
      · have hl := ih (x-1) (by omega) (y+1) (by omega) (by omega) (by omega)
        rw [show y+1+(x-1) = y+x by omega] at hl
        have := Nat.monotone_primeCounting (show x-1 ≤ x by omega)
        omega

end OMA.P_HL452

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.P_HL452.bounded
