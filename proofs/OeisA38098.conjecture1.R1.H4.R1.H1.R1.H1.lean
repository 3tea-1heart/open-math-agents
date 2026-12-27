import OMAReductions.R_OeisA38098_conjecture1_R1_H4_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A038098 and the finite estimate in PR #387008.

open Finset Real

namespace PrimeLogSum

/-- Each nonprime contributes the endpoint to the product, so its
contribution to the difference of logarithms is zero. -/
private def val (p : ℕ) : ℕ :=
  if p ≤ 32 then (if p.Prime then p else 1048576)
  else if p ≤ 1024 then
    bif (Nat.gcd p (Nat.factorial 32) == 1) then p else 1048576
  else bif (Nat.gcd p (Nat.factorial 1024) == 1) then p else 1048576

private theorem test_iff {p r : ℕ} (hp : 1 < p) (hr : r < p)
    (hle : p ≤ r ^ 2) : (Nat.gcd p r.factorial == 1) = true ↔ p.Prime := by
  rw [beq_iff_eq]
  change p.Coprime r.factorial ↔ p.Prime
  rw [Nat.coprime_factorial_iff hp.ne']
  constructor
  · intro h
    by_contra hn
    exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hle))
      (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
  · intro h
    rwa [h.minFac_eq]

private theorem val_eq {p : ℕ} (hp : p ≤ 1048576) :
    val p = if p.Prime then p else 1048576 := by
  unfold val
  split
  · rfl
  · split
    · have ht := test_iff (p := p) (r := 32) (by omega) (by omega) (by omega)
      by_cases h : p.Prime
      · rw [ht.mpr h, if_pos h]; rfl
      · rw [Bool.eq_false_iff.mpr (mt ht.mp h), if_neg h]; rfl
    · have ht := test_iff (p := p) (r := 1024) (by omega) (by omega) (by omega)
      by_cases h : p.Prime
      · rw [ht.mpr h, if_pos h]; rfl
      · rw [Bool.eq_false_iff.mpr (mt ht.mp h), if_neg h]; rfl

/-- Use a balanced tree so intermediate products stay small. -/
private def pack : ℕ → ℕ → ℕ
  | 0, n => val n
  | d+1, n => pack d n * pack d (n + 2^d)

private theorem pack_eq (d n : ℕ) :
    pack d n = ∏ p ∈ Ico n (n + 2^d), val p := by
  induction d generalizing n with
  | zero => simp [pack, Nat.Ico_succ_singleton]
  | succ d ih =>
    rw [pack, ih, ih, pow_succ, show n + 2^d * 2 = n + 2^d + 2^d by omega]
    exact prod_Ico_consecutive val (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Integer upper and lower bounds, aggregated before taking any real logs. -/
private structure Bracket (d n lo hi : ℕ) : Prop where
  low : 2^lo ≤ pack d n
  high : pack d n < 2^hi

private def tested (k x : ℕ) : Bool :=
  Nat.ble (1 <<< k) x && Nat.blt x (1 <<< (k+1))

private theorem from_test {d n k : ℕ} (h : tested k (pack d n) = true) :
    Bracket d n k (k+1) := by
  simp only [tested, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.shiftLeft_eq, one_mul] at h
  exact ⟨h.1, h.2⟩

private theorem join {d n a b c e : ℕ}
    (l : Bracket d n a b) (r : Bracket d (n + 2^d) c e) :
    Bracket (d+1) n (a+c) (b+e) := by
  constructor
  · rw [pack, pow_add]
    exact Nat.mul_le_mul l.low r.low
  · rw [pack, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt l.high r.high

/-- Take the logarithm only after combining all integer inequalities. -/
private theorem to_logs {lo hi : ℕ} (h : Bracket 20 1 lo hi) :
    (lo : ℝ) * log 2 ≤ log (pack 20 1 : ℝ) ∧
    log (pack 20 1 : ℝ) ≤ (hi : ℝ) * log 2 := by
  have l : (2 : ℝ)^lo ≤ (pack 20 1 : ℝ) := by exact_mod_cast h.low
  have u : (pack 20 1 : ℝ) ≤ (2 : ℝ)^hi := by exact_mod_cast h.high.le
  have hpos : 0 < (2 : ℝ)^lo := by positivity
  rw [← log_pow, ← log_pow]
  exact ⟨log_le_log hpos l, log_le_log (hpos.trans_le l) u⟩

private theorem as_product :
    (∑ p ∈ (1048576:ℕ).primesLE, (log 1048576 - log p)) =
    20971520 * log 2 - log (pack 20 1 : ℝ) := by
  let s := Ico 1 (1 + 2^20 : ℕ)
  have le (p : ℕ) (hp : p ∈ s) : p ≤ 1048576 := by
    have hu := (mem_Ico.mp hp).2
    omega
  have hs : Nat.primesLE 1048576 = s.filter Nat.Prime := by
    ext p
    rw [Nat.mem_primesLE, mem_filter, mem_Ico]
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨⟨h.pos, by omega⟩, h⟩
    · rintro ⟨⟨_, hu⟩, h⟩
      exact ⟨by omega, h⟩
  have hv (p : ℕ) (hp : p ∈ s) : (val p : ℝ) ≠ 0 := by
    rw [val_eq (le p hp)]
    split
    · rename_i h
      exact Nat.cast_ne_zero.mpr h.ne_zero
    · norm_num
  rw [hs, sum_filter]
  calc
    _ = ∑ p ∈ s, (log 1048576 - log (val p)) := by
      refine sum_congr rfl fun p hp => ?_
      rw [val_eq (le p hp)]
      split <;> norm_num
    _ = _ := by
      have count : s.card = 1048576 := by
        rw [show s = Ico 1 (1 + 2^20) from rfl, Nat.card_Ico]
        norm_num
      rw [sum_sub_distrib, sum_const, count, nsmul_eq_mul, ← Real.log_prod hv, pack_eq,
        Nat.cast_prod]
      have e : log 1048576 = (20 : ℝ) * log 2 := by
        rw [show (1048576 : ℝ) = 2^20 by norm_num, log_pow]
        norm_num
      rw [e, ← mul_assoc, show ((1048576:ℕ) : ℝ) * 20 = 20971520 by norm_num]

private theorem finish (h : Bracket 20 1 20841929 20841961) :
    (∑ p ∈ (1048576:ℕ).primesLE, (log 1048576 - log p)) ∈ Set.Icc (89800:ℝ) 89900 := by
  obtain ⟨hl, hu⟩ := to_logs h
  norm_num only [Nat.cast_ofNat] at hl hu
  rw [as_product, Set.mem_Icc]
  constructor
  · linarith only [hu, log_two_gt_d9]
  · linarith only [hl, log_two_lt_d9]

-- Each block is checked by the kernel. Each loses less than one binary digit.
set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem all_blocks : Bracket 20 1 20841929 20841961 := by
  have b0 : Bracket 15 1 632028 632029 := from_test (by decide +kernel)
  have b1 : Bracket 15 32769 641877 641878 := from_test (by decide +kernel)
  have b2 : Bracket 15 65537 644669 644670 := from_test (by decide +kernel)
  have b3 : Bracket 15 98305 646366 646367 := from_test (by decide +kernel)
  have b4 : Bracket 15 131073 647572 647573 := from_test (by decide +kernel)
  have b5 : Bracket 15 163841 648482 648483 := from_test (by decide +kernel)
  have b6 : Bracket 15 196609 649204 649205 := from_test (by decide +kernel)
  have b7 : Bracket 15 229377 649870 649871 := from_test (by decide +kernel)
  have b8 : Bracket 15 262145 650369 650370 := from_test (by decide +kernel)
  have b9 : Bracket 15 294913 650776 650777 := from_test (by decide +kernel)
  have b10 : Bracket 15 327681 651232 651233 := from_test (by decide +kernel)
  have b11 : Bracket 15 360449 651601 651602 := from_test (by decide +kernel)
  have b12 : Bracket 15 393217 651947 651948 := from_test (by decide +kernel)
  have b13 : Bracket 15 425985 652223 652224 := from_test (by decide +kernel)
  have b14 : Bracket 15 458753 652487 652488 := from_test (by decide +kernel)
  have b15 : Bracket 15 491521 652737 652738 := from_test (by decide +kernel)
  have b16 : Bracket 15 524289 653001 653002 := from_test (by decide +kernel)
  have b17 : Bracket 15 557057 653199 653200 := from_test (by decide +kernel)
  have b18 : Bracket 15 589825 653411 653412 := from_test (by decide +kernel)
  have b19 : Bracket 15 622593 653628 653629 := from_test (by decide +kernel)
  have b20 : Bracket 15 655361 653789 653790 := from_test (by decide +kernel)
  have b21 : Bracket 15 688129 653968 653969 := from_test (by decide +kernel)
  have b22 : Bracket 15 720897 654132 654133 := from_test (by decide +kernel)
  have b23 : Bracket 15 753665 654274 654275 := from_test (by decide +kernel)
  have b24 : Bracket 15 786433 654433 654434 := from_test (by decide +kernel)
  have b25 : Bracket 15 819201 654567 654568 := from_test (by decide +kernel)
  have b26 : Bracket 15 851969 654705 654706 := from_test (by decide +kernel)
  have b27 : Bracket 15 884737 654839 654840 := from_test (by decide +kernel)
  have b28 : Bracket 15 917505 654961 654962 := from_test (by decide +kernel)
  have b29 : Bracket 15 950273 655083 655084 := from_test (by decide +kernel)
  have b30 : Bracket 15 983041 655194 655195 := from_test (by decide +kernel)
  have b31 : Bracket 15 1015809 655305 655306 := from_test (by decide +kernel)
  have b32 : Bracket 16 1 1273905 1273907 := join b0 b1
  have b33 : Bracket 16 65537 1291035 1291037 := join b2 b3
  have b34 : Bracket 16 131073 1296054 1296056 := join b4 b5
  have b35 : Bracket 16 196609 1299074 1299076 := join b6 b7
  have b36 : Bracket 16 262145 1301145 1301147 := join b8 b9
  have b37 : Bracket 16 327681 1302833 1302835 := join b10 b11
  have b38 : Bracket 16 393217 1304170 1304172 := join b12 b13
  have b39 : Bracket 16 458753 1305224 1305226 := join b14 b15
  have b40 : Bracket 16 524289 1306200 1306202 := join b16 b17
  have b41 : Bracket 16 589825 1307039 1307041 := join b18 b19
  have b42 : Bracket 16 655361 1307757 1307759 := join b20 b21
  have b43 : Bracket 16 720897 1308406 1308408 := join b22 b23
  have b44 : Bracket 16 786433 1309000 1309002 := join b24 b25
  have b45 : Bracket 16 851969 1309544 1309546 := join b26 b27
  have b46 : Bracket 16 917505 1310044 1310046 := join b28 b29
  have b47 : Bracket 16 983041 1310499 1310501 := join b30 b31
  have b48 : Bracket 17 1 2564940 2564944 := join b32 b33
  have b49 : Bracket 17 131073 2595128 2595132 := join b34 b35
  have b50 : Bracket 17 262145 2603978 2603982 := join b36 b37
  have b51 : Bracket 17 393217 2609394 2609398 := join b38 b39
  have b52 : Bracket 17 524289 2613239 2613243 := join b40 b41
  have b53 : Bracket 17 655361 2616163 2616167 := join b42 b43
  have b54 : Bracket 17 786433 2618544 2618548 := join b44 b45
  have b55 : Bracket 17 917505 2620543 2620547 := join b46 b47
  have b56 : Bracket 18 1 5160068 5160076 := join b48 b49
  have b57 : Bracket 18 262145 5213372 5213380 := join b50 b51
  have b58 : Bracket 18 524289 5229402 5229410 := join b52 b53
  have b59 : Bracket 18 786433 5239087 5239095 := join b54 b55
  have b60 : Bracket 19 1 10373440 10373456 := join b56 b57
  have b61 : Bracket 19 524289 10468489 10468505 := join b58 b59
  have b62 : Bracket 20 1 20841929 20841961 := join b60 b61
  exact b62

end PrimeLogSum

theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R1_H4_R1_H1_R1.H1 := by
  exact PrimeLogSum.finish PrimeLogSum.all_blocks
