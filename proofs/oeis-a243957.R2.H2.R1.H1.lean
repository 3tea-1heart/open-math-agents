import OMAReductions.R_oeis_a243957_R2_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A243957. Bounded branch n = 3 mod 6.
-- Divisor data for each exponent p are from the GIMPS reports
-- https://www.mersenne.org/report_exponent/?exp_lo=243787 (replace 243787 by p).
-- All divisibilities and all three Lucas-Lehmer computations are kernel-checked.
-- The consecutive blocks keep the size of each individual reduction bounded.

namespace A243957Certificate
open LucasLehmer LucasLehmer.norm_num_ext

/-- The p-bit fold below replaces reduction of a double-length number
    by a shift, a mask, and reduction of a sum of two shorter numbers.
    Its correctness is Mathlib's modEq_mersenne. -/
private def block (p q : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    let z := (block p q x k)^2 + (q-2)
    ((z >>> p) + (z &&& q)) % q

private theorem advance (p q m i x : ℕ) (hq : q = 2^p-1) (hx : x = sModNat q m) :
    block p q x i = sModNat q (m+i) := by
  subst q
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [show m + i.succ = (m+i)+1 from rfl, sModNat, block, ih]
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    exact (modEq_mersenne _ _).symm

private theorem joinBlocks (p q m i x y : ℕ) (hq : q = 2^p-1)
    (hx : x = sModNat q m) (hy : y = block p q x i) :
    y = sModNat q (m+i) :=
  hy.trans (advance p q m i x hq hx)

private theorem nonzero (p k q y : ℕ) (hp : 3 ≤ p)
    (hk : k = p - 2) (hq : q = 2^p-1) (hy : y = sModNat q k) (hn : y ≠ 0) :
    ¬ (2^p-1).Prime := by
  subst k q y
  intro h
  have hh := lucas_lehmer_necessity p hp h
  rw [LucasLehmerTest, residue_eq_zero_iff_sMod_eq_zero p (by omega),
    ← sModNat_eq_sMod p _ (by omega)] at hh
  exact hn (by exact_mod_cast hh)

/-- Keep the value as a literal so later blocks only refer to their
    own input. The equality justifying each value is checked by Lean. -/
private def pack {x y : ℕ} (h : x = y) : {v : ℕ // v = y} := ⟨x,h⟩

namespace M88951

private def q : ℕ := (1 <<< 88951) - 1
private theorem modulus : q = 2^88951-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 88951 q 4 3200} := by
  have h := Eq.refl (block 88951 q 4 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 3200 :=
  joinBlocks 88951 q 0 3200 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 88951 q r0.val 3200} := by
  have h := Eq.refl (block 88951 q r0.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 6400 :=
  joinBlocks 88951 q 3200 3200 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 88951 q r1.val 3200} := by
  have h := Eq.refl (block 88951 q r1.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 9600 :=
  joinBlocks 88951 q 6400 3200 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 88951 q r2.val 3200} := by
  have h := Eq.refl (block 88951 q r2.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 12800 :=
  joinBlocks 88951 q 9600 3200 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 88951 q r3.val 3200} := by
  have h := Eq.refl (block 88951 q r3.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 16000 :=
  joinBlocks 88951 q 12800 3200 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 88951 q r4.val 3200} := by
  have h := Eq.refl (block 88951 q r4.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 19200 :=
  joinBlocks 88951 q 16000 3200 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 88951 q r5.val 3200} := by
  have h := Eq.refl (block 88951 q r5.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 22400 :=
  joinBlocks 88951 q 19200 3200 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 88951 q r6.val 3200} := by
  have h := Eq.refl (block 88951 q r6.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 25600 :=
  joinBlocks 88951 q 22400 3200 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 88951 q r7.val 3200} := by
  have h := Eq.refl (block 88951 q r7.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 28800 :=
  joinBlocks 88951 q 25600 3200 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 88951 q r8.val 3200} := by
  have h := Eq.refl (block 88951 q r8.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 32000 :=
  joinBlocks 88951 q 28800 3200 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 88951 q r9.val 3200} := by
  have h := Eq.refl (block 88951 q r9.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 35200 :=
  joinBlocks 88951 q 32000 3200 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 88951 q r10.val 3200} := by
  have h := Eq.refl (block 88951 q r10.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 38400 :=
  joinBlocks 88951 q 35200 3200 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 88951 q r11.val 3200} := by
  have h := Eq.refl (block 88951 q r11.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 41600 :=
  joinBlocks 88951 q 38400 3200 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 88951 q r12.val 3200} := by
  have h := Eq.refl (block 88951 q r12.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 44800 :=
  joinBlocks 88951 q 41600 3200 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 88951 q r13.val 3200} := by
  have h := Eq.refl (block 88951 q r13.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 48000 :=
  joinBlocks 88951 q 44800 3200 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 88951 q r14.val 3200} := by
  have h := Eq.refl (block 88951 q r14.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 51200 :=
  joinBlocks 88951 q 48000 3200 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 88951 q r15.val 3200} := by
  have h := Eq.refl (block 88951 q r15.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 54400 :=
  joinBlocks 88951 q 51200 3200 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 88951 q r16.val 3200} := by
  have h := Eq.refl (block 88951 q r16.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 57600 :=
  joinBlocks 88951 q 54400 3200 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r18 : {v : ℕ // v = block 88951 q r17.val 3200} := by
  have h := Eq.refl (block 88951 q r17.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 60800 :=
  joinBlocks 88951 q 57600 3200 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r19 : {v : ℕ // v = block 88951 q r18.val 3200} := by
  have h := Eq.refl (block 88951 q r18.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 64000 :=
  joinBlocks 88951 q 60800 3200 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r20 : {v : ℕ // v = block 88951 q r19.val 3200} := by
  have h := Eq.refl (block 88951 q r19.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 67200 :=
  joinBlocks 88951 q 64000 3200 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r21 : {v : ℕ // v = block 88951 q r20.val 3200} := by
  have h := Eq.refl (block 88951 q r20.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 70400 :=
  joinBlocks 88951 q 67200 3200 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r22 : {v : ℕ // v = block 88951 q r21.val 3200} := by
  have h := Eq.refl (block 88951 q r21.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 73600 :=
  joinBlocks 88951 q 70400 3200 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r23 : {v : ℕ // v = block 88951 q r22.val 3200} := by
  have h := Eq.refl (block 88951 q r22.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 76800 :=
  joinBlocks 88951 q 73600 3200 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r24 : {v : ℕ // v = block 88951 q r23.val 3200} := by
  have h := Eq.refl (block 88951 q r23.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 80000 :=
  joinBlocks 88951 q 76800 3200 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r25 : {v : ℕ // v = block 88951 q r24.val 3200} := by
  have h := Eq.refl (block 88951 q r24.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 83200 :=
  joinBlocks 88951 q 80000 3200 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r26 : {v : ℕ // v = block 88951 q r25.val 3200} := by
  have h := Eq.refl (block 88951 q r25.val 3200)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 86400 :=
  joinBlocks 88951 q 83200 3200 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r27 : {v : ℕ // v = block 88951 q r26.val 2549} := by
  have h := Eq.refl (block 88951 q r26.val 2549)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 88949 :=
  joinBlocks 88951 q 86400 2549 r26.val r27.val modulus h26 r27.property

theorem check : ¬ (2^88951-1 : ℕ).Prime :=
  nonzero 88951 88949 q r27.val (by decide) (by decide) modulus h27 (by decide +kernel)

end M88951

namespace M153499

private def q : ℕ := (1 <<< 153499) - 1
private theorem modulus : q = 2^153499-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 153499 q 4 2400} := by
  have h := Eq.refl (block 153499 q 4 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 2400 :=
  joinBlocks 153499 q 0 2400 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 153499 q r0.val 2400} := by
  have h := Eq.refl (block 153499 q r0.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 4800 :=
  joinBlocks 153499 q 2400 2400 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 153499 q r1.val 2400} := by
  have h := Eq.refl (block 153499 q r1.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 7200 :=
  joinBlocks 153499 q 4800 2400 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 153499 q r2.val 2400} := by
  have h := Eq.refl (block 153499 q r2.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 9600 :=
  joinBlocks 153499 q 7200 2400 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 153499 q r3.val 2400} := by
  have h := Eq.refl (block 153499 q r3.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 12000 :=
  joinBlocks 153499 q 9600 2400 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 153499 q r4.val 2400} := by
  have h := Eq.refl (block 153499 q r4.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 14400 :=
  joinBlocks 153499 q 12000 2400 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 153499 q r5.val 2400} := by
  have h := Eq.refl (block 153499 q r5.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 16800 :=
  joinBlocks 153499 q 14400 2400 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 153499 q r6.val 2400} := by
  have h := Eq.refl (block 153499 q r6.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 19200 :=
  joinBlocks 153499 q 16800 2400 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 153499 q r7.val 2400} := by
  have h := Eq.refl (block 153499 q r7.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 21600 :=
  joinBlocks 153499 q 19200 2400 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 153499 q r8.val 2400} := by
  have h := Eq.refl (block 153499 q r8.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 24000 :=
  joinBlocks 153499 q 21600 2400 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 153499 q r9.val 2400} := by
  have h := Eq.refl (block 153499 q r9.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 26400 :=
  joinBlocks 153499 q 24000 2400 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 153499 q r10.val 2400} := by
  have h := Eq.refl (block 153499 q r10.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 28800 :=
  joinBlocks 153499 q 26400 2400 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 153499 q r11.val 2400} := by
  have h := Eq.refl (block 153499 q r11.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 31200 :=
  joinBlocks 153499 q 28800 2400 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 153499 q r12.val 2400} := by
  have h := Eq.refl (block 153499 q r12.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 33600 :=
  joinBlocks 153499 q 31200 2400 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 153499 q r13.val 2400} := by
  have h := Eq.refl (block 153499 q r13.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 36000 :=
  joinBlocks 153499 q 33600 2400 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 153499 q r14.val 2400} := by
  have h := Eq.refl (block 153499 q r14.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 38400 :=
  joinBlocks 153499 q 36000 2400 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 153499 q r15.val 2400} := by
  have h := Eq.refl (block 153499 q r15.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 40800 :=
  joinBlocks 153499 q 38400 2400 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 153499 q r16.val 2400} := by
  have h := Eq.refl (block 153499 q r16.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 43200 :=
  joinBlocks 153499 q 40800 2400 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r18 : {v : ℕ // v = block 153499 q r17.val 2400} := by
  have h := Eq.refl (block 153499 q r17.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 45600 :=
  joinBlocks 153499 q 43200 2400 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r19 : {v : ℕ // v = block 153499 q r18.val 2400} := by
  have h := Eq.refl (block 153499 q r18.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 48000 :=
  joinBlocks 153499 q 45600 2400 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r20 : {v : ℕ // v = block 153499 q r19.val 2400} := by
  have h := Eq.refl (block 153499 q r19.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 50400 :=
  joinBlocks 153499 q 48000 2400 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r21 : {v : ℕ // v = block 153499 q r20.val 2400} := by
  have h := Eq.refl (block 153499 q r20.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 52800 :=
  joinBlocks 153499 q 50400 2400 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r22 : {v : ℕ // v = block 153499 q r21.val 2400} := by
  have h := Eq.refl (block 153499 q r21.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 55200 :=
  joinBlocks 153499 q 52800 2400 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r23 : {v : ℕ // v = block 153499 q r22.val 2400} := by
  have h := Eq.refl (block 153499 q r22.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 57600 :=
  joinBlocks 153499 q 55200 2400 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r24 : {v : ℕ // v = block 153499 q r23.val 2400} := by
  have h := Eq.refl (block 153499 q r23.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 60000 :=
  joinBlocks 153499 q 57600 2400 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r25 : {v : ℕ // v = block 153499 q r24.val 2400} := by
  have h := Eq.refl (block 153499 q r24.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 62400 :=
  joinBlocks 153499 q 60000 2400 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r26 : {v : ℕ // v = block 153499 q r25.val 2400} := by
  have h := Eq.refl (block 153499 q r25.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 64800 :=
  joinBlocks 153499 q 62400 2400 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r27 : {v : ℕ // v = block 153499 q r26.val 2400} := by
  have h := Eq.refl (block 153499 q r26.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 67200 :=
  joinBlocks 153499 q 64800 2400 r26.val r27.val modulus h26 r27.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r28 : {v : ℕ // v = block 153499 q r27.val 2400} := by
  have h := Eq.refl (block 153499 q r27.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h28 : r28.val = sModNat q 69600 :=
  joinBlocks 153499 q 67200 2400 r27.val r28.val modulus h27 r28.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r29 : {v : ℕ // v = block 153499 q r28.val 2400} := by
  have h := Eq.refl (block 153499 q r28.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h29 : r29.val = sModNat q 72000 :=
  joinBlocks 153499 q 69600 2400 r28.val r29.val modulus h28 r29.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r30 : {v : ℕ // v = block 153499 q r29.val 2400} := by
  have h := Eq.refl (block 153499 q r29.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h30 : r30.val = sModNat q 74400 :=
  joinBlocks 153499 q 72000 2400 r29.val r30.val modulus h29 r30.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r31 : {v : ℕ // v = block 153499 q r30.val 2400} := by
  have h := Eq.refl (block 153499 q r30.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h31 : r31.val = sModNat q 76800 :=
  joinBlocks 153499 q 74400 2400 r30.val r31.val modulus h30 r31.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r32 : {v : ℕ // v = block 153499 q r31.val 2400} := by
  have h := Eq.refl (block 153499 q r31.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h32 : r32.val = sModNat q 79200 :=
  joinBlocks 153499 q 76800 2400 r31.val r32.val modulus h31 r32.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r33 : {v : ℕ // v = block 153499 q r32.val 2400} := by
  have h := Eq.refl (block 153499 q r32.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h33 : r33.val = sModNat q 81600 :=
  joinBlocks 153499 q 79200 2400 r32.val r33.val modulus h32 r33.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r34 : {v : ℕ // v = block 153499 q r33.val 2400} := by
  have h := Eq.refl (block 153499 q r33.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h34 : r34.val = sModNat q 84000 :=
  joinBlocks 153499 q 81600 2400 r33.val r34.val modulus h33 r34.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r35 : {v : ℕ // v = block 153499 q r34.val 2400} := by
  have h := Eq.refl (block 153499 q r34.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h35 : r35.val = sModNat q 86400 :=
  joinBlocks 153499 q 84000 2400 r34.val r35.val modulus h34 r35.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r36 : {v : ℕ // v = block 153499 q r35.val 2400} := by
  have h := Eq.refl (block 153499 q r35.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h36 : r36.val = sModNat q 88800 :=
  joinBlocks 153499 q 86400 2400 r35.val r36.val modulus h35 r36.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r37 : {v : ℕ // v = block 153499 q r36.val 2400} := by
  have h := Eq.refl (block 153499 q r36.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h37 : r37.val = sModNat q 91200 :=
  joinBlocks 153499 q 88800 2400 r36.val r37.val modulus h36 r37.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r38 : {v : ℕ // v = block 153499 q r37.val 2400} := by
  have h := Eq.refl (block 153499 q r37.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h38 : r38.val = sModNat q 93600 :=
  joinBlocks 153499 q 91200 2400 r37.val r38.val modulus h37 r38.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r39 : {v : ℕ // v = block 153499 q r38.val 2400} := by
  have h := Eq.refl (block 153499 q r38.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h39 : r39.val = sModNat q 96000 :=
  joinBlocks 153499 q 93600 2400 r38.val r39.val modulus h38 r39.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r40 : {v : ℕ // v = block 153499 q r39.val 2400} := by
  have h := Eq.refl (block 153499 q r39.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h40 : r40.val = sModNat q 98400 :=
  joinBlocks 153499 q 96000 2400 r39.val r40.val modulus h39 r40.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r41 : {v : ℕ // v = block 153499 q r40.val 2400} := by
  have h := Eq.refl (block 153499 q r40.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h41 : r41.val = sModNat q 100800 :=
  joinBlocks 153499 q 98400 2400 r40.val r41.val modulus h40 r41.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r42 : {v : ℕ // v = block 153499 q r41.val 2400} := by
  have h := Eq.refl (block 153499 q r41.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h42 : r42.val = sModNat q 103200 :=
  joinBlocks 153499 q 100800 2400 r41.val r42.val modulus h41 r42.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r43 : {v : ℕ // v = block 153499 q r42.val 2400} := by
  have h := Eq.refl (block 153499 q r42.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h43 : r43.val = sModNat q 105600 :=
  joinBlocks 153499 q 103200 2400 r42.val r43.val modulus h42 r43.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r44 : {v : ℕ // v = block 153499 q r43.val 2400} := by
  have h := Eq.refl (block 153499 q r43.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h44 : r44.val = sModNat q 108000 :=
  joinBlocks 153499 q 105600 2400 r43.val r44.val modulus h43 r44.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r45 : {v : ℕ // v = block 153499 q r44.val 2400} := by
  have h := Eq.refl (block 153499 q r44.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h45 : r45.val = sModNat q 110400 :=
  joinBlocks 153499 q 108000 2400 r44.val r45.val modulus h44 r45.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r46 : {v : ℕ // v = block 153499 q r45.val 2400} := by
  have h := Eq.refl (block 153499 q r45.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h46 : r46.val = sModNat q 112800 :=
  joinBlocks 153499 q 110400 2400 r45.val r46.val modulus h45 r46.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r47 : {v : ℕ // v = block 153499 q r46.val 2400} := by
  have h := Eq.refl (block 153499 q r46.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h47 : r47.val = sModNat q 115200 :=
  joinBlocks 153499 q 112800 2400 r46.val r47.val modulus h46 r47.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r48 : {v : ℕ // v = block 153499 q r47.val 2400} := by
  have h := Eq.refl (block 153499 q r47.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h48 : r48.val = sModNat q 117600 :=
  joinBlocks 153499 q 115200 2400 r47.val r48.val modulus h47 r48.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r49 : {v : ℕ // v = block 153499 q r48.val 2400} := by
  have h := Eq.refl (block 153499 q r48.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h49 : r49.val = sModNat q 120000 :=
  joinBlocks 153499 q 117600 2400 r48.val r49.val modulus h48 r49.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r50 : {v : ℕ // v = block 153499 q r49.val 2400} := by
  have h := Eq.refl (block 153499 q r49.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h50 : r50.val = sModNat q 122400 :=
  joinBlocks 153499 q 120000 2400 r49.val r50.val modulus h49 r50.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r51 : {v : ℕ // v = block 153499 q r50.val 2400} := by
  have h := Eq.refl (block 153499 q r50.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h51 : r51.val = sModNat q 124800 :=
  joinBlocks 153499 q 122400 2400 r50.val r51.val modulus h50 r51.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r52 : {v : ℕ // v = block 153499 q r51.val 2400} := by
  have h := Eq.refl (block 153499 q r51.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h52 : r52.val = sModNat q 127200 :=
  joinBlocks 153499 q 124800 2400 r51.val r52.val modulus h51 r52.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r53 : {v : ℕ // v = block 153499 q r52.val 2400} := by
  have h := Eq.refl (block 153499 q r52.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h53 : r53.val = sModNat q 129600 :=
  joinBlocks 153499 q 127200 2400 r52.val r53.val modulus h52 r53.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r54 : {v : ℕ // v = block 153499 q r53.val 2400} := by
  have h := Eq.refl (block 153499 q r53.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h54 : r54.val = sModNat q 132000 :=
  joinBlocks 153499 q 129600 2400 r53.val r54.val modulus h53 r54.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r55 : {v : ℕ // v = block 153499 q r54.val 2400} := by
  have h := Eq.refl (block 153499 q r54.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h55 : r55.val = sModNat q 134400 :=
  joinBlocks 153499 q 132000 2400 r54.val r55.val modulus h54 r55.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r56 : {v : ℕ // v = block 153499 q r55.val 2400} := by
  have h := Eq.refl (block 153499 q r55.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h56 : r56.val = sModNat q 136800 :=
  joinBlocks 153499 q 134400 2400 r55.val r56.val modulus h55 r56.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r57 : {v : ℕ // v = block 153499 q r56.val 2400} := by
  have h := Eq.refl (block 153499 q r56.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h57 : r57.val = sModNat q 139200 :=
  joinBlocks 153499 q 136800 2400 r56.val r57.val modulus h56 r57.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r58 : {v : ℕ // v = block 153499 q r57.val 2400} := by
  have h := Eq.refl (block 153499 q r57.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h58 : r58.val = sModNat q 141600 :=
  joinBlocks 153499 q 139200 2400 r57.val r58.val modulus h57 r58.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r59 : {v : ℕ // v = block 153499 q r58.val 2400} := by
  have h := Eq.refl (block 153499 q r58.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h59 : r59.val = sModNat q 144000 :=
  joinBlocks 153499 q 141600 2400 r58.val r59.val modulus h58 r59.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r60 : {v : ℕ // v = block 153499 q r59.val 2400} := by
  have h := Eq.refl (block 153499 q r59.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h60 : r60.val = sModNat q 146400 :=
  joinBlocks 153499 q 144000 2400 r59.val r60.val modulus h59 r60.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r61 : {v : ℕ // v = block 153499 q r60.val 2400} := by
  have h := Eq.refl (block 153499 q r60.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h61 : r61.val = sModNat q 148800 :=
  joinBlocks 153499 q 146400 2400 r60.val r61.val modulus h60 r61.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r62 : {v : ℕ // v = block 153499 q r61.val 2400} := by
  have h := Eq.refl (block 153499 q r61.val 2400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h62 : r62.val = sModNat q 151200 :=
  joinBlocks 153499 q 148800 2400 r61.val r62.val modulus h61 r62.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r63 : {v : ℕ // v = block 153499 q r62.val 2297} := by
  have h := Eq.refl (block 153499 q r62.val 2297)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h63 : r63.val = sModNat q 153497 :=
  joinBlocks 153499 q 151200 2297 r62.val r63.val modulus h62 r63.property

theorem check : ¬ (2^153499-1 : ℕ).Prime :=
  nonzero 153499 153497 q r63.val (by decide) (by decide) modulus h63 (by decide +kernel)

end M153499

namespace M227299

private def q : ℕ := (1 <<< 227299) - 1
private theorem modulus : q = 2^227299-1 := by
  rw [q, Nat.shiftLeft_eq, one_mul]

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r0 : {v : ℕ // v = block 227299 q 4 1800} := by
  have h := Eq.refl (block 227299 q 4 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 1800 :=
  joinBlocks 227299 q 0 1800 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r1 : {v : ℕ // v = block 227299 q r0.val 1800} := by
  have h := Eq.refl (block 227299 q r0.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 3600 :=
  joinBlocks 227299 q 1800 1800 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r2 : {v : ℕ // v = block 227299 q r1.val 1800} := by
  have h := Eq.refl (block 227299 q r1.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 5400 :=
  joinBlocks 227299 q 3600 1800 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r3 : {v : ℕ // v = block 227299 q r2.val 1800} := by
  have h := Eq.refl (block 227299 q r2.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 7200 :=
  joinBlocks 227299 q 5400 1800 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r4 : {v : ℕ // v = block 227299 q r3.val 1800} := by
  have h := Eq.refl (block 227299 q r3.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 9000 :=
  joinBlocks 227299 q 7200 1800 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r5 : {v : ℕ // v = block 227299 q r4.val 1800} := by
  have h := Eq.refl (block 227299 q r4.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 10800 :=
  joinBlocks 227299 q 9000 1800 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r6 : {v : ℕ // v = block 227299 q r5.val 1800} := by
  have h := Eq.refl (block 227299 q r5.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 12600 :=
  joinBlocks 227299 q 10800 1800 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r7 : {v : ℕ // v = block 227299 q r6.val 1800} := by
  have h := Eq.refl (block 227299 q r6.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 14400 :=
  joinBlocks 227299 q 12600 1800 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r8 : {v : ℕ // v = block 227299 q r7.val 1800} := by
  have h := Eq.refl (block 227299 q r7.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 16200 :=
  joinBlocks 227299 q 14400 1800 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r9 : {v : ℕ // v = block 227299 q r8.val 1800} := by
  have h := Eq.refl (block 227299 q r8.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 18000 :=
  joinBlocks 227299 q 16200 1800 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r10 : {v : ℕ // v = block 227299 q r9.val 1800} := by
  have h := Eq.refl (block 227299 q r9.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 19800 :=
  joinBlocks 227299 q 18000 1800 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r11 : {v : ℕ // v = block 227299 q r10.val 1800} := by
  have h := Eq.refl (block 227299 q r10.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 21600 :=
  joinBlocks 227299 q 19800 1800 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r12 : {v : ℕ // v = block 227299 q r11.val 1800} := by
  have h := Eq.refl (block 227299 q r11.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 23400 :=
  joinBlocks 227299 q 21600 1800 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r13 : {v : ℕ // v = block 227299 q r12.val 1800} := by
  have h := Eq.refl (block 227299 q r12.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 25200 :=
  joinBlocks 227299 q 23400 1800 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r14 : {v : ℕ // v = block 227299 q r13.val 1800} := by
  have h := Eq.refl (block 227299 q r13.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 27000 :=
  joinBlocks 227299 q 25200 1800 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r15 : {v : ℕ // v = block 227299 q r14.val 1800} := by
  have h := Eq.refl (block 227299 q r14.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 28800 :=
  joinBlocks 227299 q 27000 1800 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r16 : {v : ℕ // v = block 227299 q r15.val 1800} := by
  have h := Eq.refl (block 227299 q r15.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 30600 :=
  joinBlocks 227299 q 28800 1800 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r17 : {v : ℕ // v = block 227299 q r16.val 1800} := by
  have h := Eq.refl (block 227299 q r16.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 32400 :=
  joinBlocks 227299 q 30600 1800 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r18 : {v : ℕ // v = block 227299 q r17.val 1800} := by
  have h := Eq.refl (block 227299 q r17.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 34200 :=
  joinBlocks 227299 q 32400 1800 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r19 : {v : ℕ // v = block 227299 q r18.val 1800} := by
  have h := Eq.refl (block 227299 q r18.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 36000 :=
  joinBlocks 227299 q 34200 1800 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r20 : {v : ℕ // v = block 227299 q r19.val 1800} := by
  have h := Eq.refl (block 227299 q r19.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 37800 :=
  joinBlocks 227299 q 36000 1800 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r21 : {v : ℕ // v = block 227299 q r20.val 1800} := by
  have h := Eq.refl (block 227299 q r20.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 39600 :=
  joinBlocks 227299 q 37800 1800 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r22 : {v : ℕ // v = block 227299 q r21.val 1800} := by
  have h := Eq.refl (block 227299 q r21.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 41400 :=
  joinBlocks 227299 q 39600 1800 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r23 : {v : ℕ // v = block 227299 q r22.val 1800} := by
  have h := Eq.refl (block 227299 q r22.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 43200 :=
  joinBlocks 227299 q 41400 1800 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r24 : {v : ℕ // v = block 227299 q r23.val 1800} := by
  have h := Eq.refl (block 227299 q r23.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 45000 :=
  joinBlocks 227299 q 43200 1800 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r25 : {v : ℕ // v = block 227299 q r24.val 1800} := by
  have h := Eq.refl (block 227299 q r24.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 46800 :=
  joinBlocks 227299 q 45000 1800 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r26 : {v : ℕ // v = block 227299 q r25.val 1800} := by
  have h := Eq.refl (block 227299 q r25.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 48600 :=
  joinBlocks 227299 q 46800 1800 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r27 : {v : ℕ // v = block 227299 q r26.val 1800} := by
  have h := Eq.refl (block 227299 q r26.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 50400 :=
  joinBlocks 227299 q 48600 1800 r26.val r27.val modulus h26 r27.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r28 : {v : ℕ // v = block 227299 q r27.val 1800} := by
  have h := Eq.refl (block 227299 q r27.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h28 : r28.val = sModNat q 52200 :=
  joinBlocks 227299 q 50400 1800 r27.val r28.val modulus h27 r28.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r29 : {v : ℕ // v = block 227299 q r28.val 1800} := by
  have h := Eq.refl (block 227299 q r28.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h29 : r29.val = sModNat q 54000 :=
  joinBlocks 227299 q 52200 1800 r28.val r29.val modulus h28 r29.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r30 : {v : ℕ // v = block 227299 q r29.val 1800} := by
  have h := Eq.refl (block 227299 q r29.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h30 : r30.val = sModNat q 55800 :=
  joinBlocks 227299 q 54000 1800 r29.val r30.val modulus h29 r30.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r31 : {v : ℕ // v = block 227299 q r30.val 1800} := by
  have h := Eq.refl (block 227299 q r30.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h31 : r31.val = sModNat q 57600 :=
  joinBlocks 227299 q 55800 1800 r30.val r31.val modulus h30 r31.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r32 : {v : ℕ // v = block 227299 q r31.val 1800} := by
  have h := Eq.refl (block 227299 q r31.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h32 : r32.val = sModNat q 59400 :=
  joinBlocks 227299 q 57600 1800 r31.val r32.val modulus h31 r32.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r33 : {v : ℕ // v = block 227299 q r32.val 1800} := by
  have h := Eq.refl (block 227299 q r32.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h33 : r33.val = sModNat q 61200 :=
  joinBlocks 227299 q 59400 1800 r32.val r33.val modulus h32 r33.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r34 : {v : ℕ // v = block 227299 q r33.val 1800} := by
  have h := Eq.refl (block 227299 q r33.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h34 : r34.val = sModNat q 63000 :=
  joinBlocks 227299 q 61200 1800 r33.val r34.val modulus h33 r34.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r35 : {v : ℕ // v = block 227299 q r34.val 1800} := by
  have h := Eq.refl (block 227299 q r34.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h35 : r35.val = sModNat q 64800 :=
  joinBlocks 227299 q 63000 1800 r34.val r35.val modulus h34 r35.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r36 : {v : ℕ // v = block 227299 q r35.val 1800} := by
  have h := Eq.refl (block 227299 q r35.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h36 : r36.val = sModNat q 66600 :=
  joinBlocks 227299 q 64800 1800 r35.val r36.val modulus h35 r36.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r37 : {v : ℕ // v = block 227299 q r36.val 1800} := by
  have h := Eq.refl (block 227299 q r36.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h37 : r37.val = sModNat q 68400 :=
  joinBlocks 227299 q 66600 1800 r36.val r37.val modulus h36 r37.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r38 : {v : ℕ // v = block 227299 q r37.val 1800} := by
  have h := Eq.refl (block 227299 q r37.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h38 : r38.val = sModNat q 70200 :=
  joinBlocks 227299 q 68400 1800 r37.val r38.val modulus h37 r38.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r39 : {v : ℕ // v = block 227299 q r38.val 1800} := by
  have h := Eq.refl (block 227299 q r38.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h39 : r39.val = sModNat q 72000 :=
  joinBlocks 227299 q 70200 1800 r38.val r39.val modulus h38 r39.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r40 : {v : ℕ // v = block 227299 q r39.val 1800} := by
  have h := Eq.refl (block 227299 q r39.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h40 : r40.val = sModNat q 73800 :=
  joinBlocks 227299 q 72000 1800 r39.val r40.val modulus h39 r40.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r41 : {v : ℕ // v = block 227299 q r40.val 1800} := by
  have h := Eq.refl (block 227299 q r40.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h41 : r41.val = sModNat q 75600 :=
  joinBlocks 227299 q 73800 1800 r40.val r41.val modulus h40 r41.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r42 : {v : ℕ // v = block 227299 q r41.val 1800} := by
  have h := Eq.refl (block 227299 q r41.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h42 : r42.val = sModNat q 77400 :=
  joinBlocks 227299 q 75600 1800 r41.val r42.val modulus h41 r42.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r43 : {v : ℕ // v = block 227299 q r42.val 1800} := by
  have h := Eq.refl (block 227299 q r42.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h43 : r43.val = sModNat q 79200 :=
  joinBlocks 227299 q 77400 1800 r42.val r43.val modulus h42 r43.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r44 : {v : ℕ // v = block 227299 q r43.val 1800} := by
  have h := Eq.refl (block 227299 q r43.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h44 : r44.val = sModNat q 81000 :=
  joinBlocks 227299 q 79200 1800 r43.val r44.val modulus h43 r44.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r45 : {v : ℕ // v = block 227299 q r44.val 1800} := by
  have h := Eq.refl (block 227299 q r44.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h45 : r45.val = sModNat q 82800 :=
  joinBlocks 227299 q 81000 1800 r44.val r45.val modulus h44 r45.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r46 : {v : ℕ // v = block 227299 q r45.val 1800} := by
  have h := Eq.refl (block 227299 q r45.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h46 : r46.val = sModNat q 84600 :=
  joinBlocks 227299 q 82800 1800 r45.val r46.val modulus h45 r46.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r47 : {v : ℕ // v = block 227299 q r46.val 1800} := by
  have h := Eq.refl (block 227299 q r46.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h47 : r47.val = sModNat q 86400 :=
  joinBlocks 227299 q 84600 1800 r46.val r47.val modulus h46 r47.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r48 : {v : ℕ // v = block 227299 q r47.val 1800} := by
  have h := Eq.refl (block 227299 q r47.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h48 : r48.val = sModNat q 88200 :=
  joinBlocks 227299 q 86400 1800 r47.val r48.val modulus h47 r48.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r49 : {v : ℕ // v = block 227299 q r48.val 1800} := by
  have h := Eq.refl (block 227299 q r48.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h49 : r49.val = sModNat q 90000 :=
  joinBlocks 227299 q 88200 1800 r48.val r49.val modulus h48 r49.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r50 : {v : ℕ // v = block 227299 q r49.val 1800} := by
  have h := Eq.refl (block 227299 q r49.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h50 : r50.val = sModNat q 91800 :=
  joinBlocks 227299 q 90000 1800 r49.val r50.val modulus h49 r50.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r51 : {v : ℕ // v = block 227299 q r50.val 1800} := by
  have h := Eq.refl (block 227299 q r50.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h51 : r51.val = sModNat q 93600 :=
  joinBlocks 227299 q 91800 1800 r50.val r51.val modulus h50 r51.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r52 : {v : ℕ // v = block 227299 q r51.val 1800} := by
  have h := Eq.refl (block 227299 q r51.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h52 : r52.val = sModNat q 95400 :=
  joinBlocks 227299 q 93600 1800 r51.val r52.val modulus h51 r52.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r53 : {v : ℕ // v = block 227299 q r52.val 1800} := by
  have h := Eq.refl (block 227299 q r52.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h53 : r53.val = sModNat q 97200 :=
  joinBlocks 227299 q 95400 1800 r52.val r53.val modulus h52 r53.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r54 : {v : ℕ // v = block 227299 q r53.val 1800} := by
  have h := Eq.refl (block 227299 q r53.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h54 : r54.val = sModNat q 99000 :=
  joinBlocks 227299 q 97200 1800 r53.val r54.val modulus h53 r54.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r55 : {v : ℕ // v = block 227299 q r54.val 1800} := by
  have h := Eq.refl (block 227299 q r54.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h55 : r55.val = sModNat q 100800 :=
  joinBlocks 227299 q 99000 1800 r54.val r55.val modulus h54 r55.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r56 : {v : ℕ // v = block 227299 q r55.val 1800} := by
  have h := Eq.refl (block 227299 q r55.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h56 : r56.val = sModNat q 102600 :=
  joinBlocks 227299 q 100800 1800 r55.val r56.val modulus h55 r56.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r57 : {v : ℕ // v = block 227299 q r56.val 1800} := by
  have h := Eq.refl (block 227299 q r56.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h57 : r57.val = sModNat q 104400 :=
  joinBlocks 227299 q 102600 1800 r56.val r57.val modulus h56 r57.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r58 : {v : ℕ // v = block 227299 q r57.val 1800} := by
  have h := Eq.refl (block 227299 q r57.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h58 : r58.val = sModNat q 106200 :=
  joinBlocks 227299 q 104400 1800 r57.val r58.val modulus h57 r58.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r59 : {v : ℕ // v = block 227299 q r58.val 1800} := by
  have h := Eq.refl (block 227299 q r58.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h59 : r59.val = sModNat q 108000 :=
  joinBlocks 227299 q 106200 1800 r58.val r59.val modulus h58 r59.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r60 : {v : ℕ // v = block 227299 q r59.val 1800} := by
  have h := Eq.refl (block 227299 q r59.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h60 : r60.val = sModNat q 109800 :=
  joinBlocks 227299 q 108000 1800 r59.val r60.val modulus h59 r60.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r61 : {v : ℕ // v = block 227299 q r60.val 1800} := by
  have h := Eq.refl (block 227299 q r60.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h61 : r61.val = sModNat q 111600 :=
  joinBlocks 227299 q 109800 1800 r60.val r61.val modulus h60 r61.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r62 : {v : ℕ // v = block 227299 q r61.val 1800} := by
  have h := Eq.refl (block 227299 q r61.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h62 : r62.val = sModNat q 113400 :=
  joinBlocks 227299 q 111600 1800 r61.val r62.val modulus h61 r62.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r63 : {v : ℕ // v = block 227299 q r62.val 1800} := by
  have h := Eq.refl (block 227299 q r62.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h63 : r63.val = sModNat q 115200 :=
  joinBlocks 227299 q 113400 1800 r62.val r63.val modulus h62 r63.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r64 : {v : ℕ // v = block 227299 q r63.val 1800} := by
  have h := Eq.refl (block 227299 q r63.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h64 : r64.val = sModNat q 117000 :=
  joinBlocks 227299 q 115200 1800 r63.val r64.val modulus h63 r64.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r65 : {v : ℕ // v = block 227299 q r64.val 1800} := by
  have h := Eq.refl (block 227299 q r64.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h65 : r65.val = sModNat q 118800 :=
  joinBlocks 227299 q 117000 1800 r64.val r65.val modulus h64 r65.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r66 : {v : ℕ // v = block 227299 q r65.val 1800} := by
  have h := Eq.refl (block 227299 q r65.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h66 : r66.val = sModNat q 120600 :=
  joinBlocks 227299 q 118800 1800 r65.val r66.val modulus h65 r66.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r67 : {v : ℕ // v = block 227299 q r66.val 1800} := by
  have h := Eq.refl (block 227299 q r66.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h67 : r67.val = sModNat q 122400 :=
  joinBlocks 227299 q 120600 1800 r66.val r67.val modulus h66 r67.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r68 : {v : ℕ // v = block 227299 q r67.val 1800} := by
  have h := Eq.refl (block 227299 q r67.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h68 : r68.val = sModNat q 124200 :=
  joinBlocks 227299 q 122400 1800 r67.val r68.val modulus h67 r68.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r69 : {v : ℕ // v = block 227299 q r68.val 1800} := by
  have h := Eq.refl (block 227299 q r68.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h69 : r69.val = sModNat q 126000 :=
  joinBlocks 227299 q 124200 1800 r68.val r69.val modulus h68 r69.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r70 : {v : ℕ // v = block 227299 q r69.val 1800} := by
  have h := Eq.refl (block 227299 q r69.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h70 : r70.val = sModNat q 127800 :=
  joinBlocks 227299 q 126000 1800 r69.val r70.val modulus h69 r70.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r71 : {v : ℕ // v = block 227299 q r70.val 1800} := by
  have h := Eq.refl (block 227299 q r70.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h71 : r71.val = sModNat q 129600 :=
  joinBlocks 227299 q 127800 1800 r70.val r71.val modulus h70 r71.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r72 : {v : ℕ // v = block 227299 q r71.val 1800} := by
  have h := Eq.refl (block 227299 q r71.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h72 : r72.val = sModNat q 131400 :=
  joinBlocks 227299 q 129600 1800 r71.val r72.val modulus h71 r72.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r73 : {v : ℕ // v = block 227299 q r72.val 1800} := by
  have h := Eq.refl (block 227299 q r72.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h73 : r73.val = sModNat q 133200 :=
  joinBlocks 227299 q 131400 1800 r72.val r73.val modulus h72 r73.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r74 : {v : ℕ // v = block 227299 q r73.val 1800} := by
  have h := Eq.refl (block 227299 q r73.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h74 : r74.val = sModNat q 135000 :=
  joinBlocks 227299 q 133200 1800 r73.val r74.val modulus h73 r74.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r75 : {v : ℕ // v = block 227299 q r74.val 1800} := by
  have h := Eq.refl (block 227299 q r74.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h75 : r75.val = sModNat q 136800 :=
  joinBlocks 227299 q 135000 1800 r74.val r75.val modulus h74 r75.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r76 : {v : ℕ // v = block 227299 q r75.val 1800} := by
  have h := Eq.refl (block 227299 q r75.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h76 : r76.val = sModNat q 138600 :=
  joinBlocks 227299 q 136800 1800 r75.val r76.val modulus h75 r76.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r77 : {v : ℕ // v = block 227299 q r76.val 1800} := by
  have h := Eq.refl (block 227299 q r76.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h77 : r77.val = sModNat q 140400 :=
  joinBlocks 227299 q 138600 1800 r76.val r77.val modulus h76 r77.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r78 : {v : ℕ // v = block 227299 q r77.val 1800} := by
  have h := Eq.refl (block 227299 q r77.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h78 : r78.val = sModNat q 142200 :=
  joinBlocks 227299 q 140400 1800 r77.val r78.val modulus h77 r78.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r79 : {v : ℕ // v = block 227299 q r78.val 1800} := by
  have h := Eq.refl (block 227299 q r78.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h79 : r79.val = sModNat q 144000 :=
  joinBlocks 227299 q 142200 1800 r78.val r79.val modulus h78 r79.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r80 : {v : ℕ // v = block 227299 q r79.val 1800} := by
  have h := Eq.refl (block 227299 q r79.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h80 : r80.val = sModNat q 145800 :=
  joinBlocks 227299 q 144000 1800 r79.val r80.val modulus h79 r80.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r81 : {v : ℕ // v = block 227299 q r80.val 1800} := by
  have h := Eq.refl (block 227299 q r80.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h81 : r81.val = sModNat q 147600 :=
  joinBlocks 227299 q 145800 1800 r80.val r81.val modulus h80 r81.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r82 : {v : ℕ // v = block 227299 q r81.val 1800} := by
  have h := Eq.refl (block 227299 q r81.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h82 : r82.val = sModNat q 149400 :=
  joinBlocks 227299 q 147600 1800 r81.val r82.val modulus h81 r82.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r83 : {v : ℕ // v = block 227299 q r82.val 1800} := by
  have h := Eq.refl (block 227299 q r82.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h83 : r83.val = sModNat q 151200 :=
  joinBlocks 227299 q 149400 1800 r82.val r83.val modulus h82 r83.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r84 : {v : ℕ // v = block 227299 q r83.val 1800} := by
  have h := Eq.refl (block 227299 q r83.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h84 : r84.val = sModNat q 153000 :=
  joinBlocks 227299 q 151200 1800 r83.val r84.val modulus h83 r84.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r85 : {v : ℕ // v = block 227299 q r84.val 1800} := by
  have h := Eq.refl (block 227299 q r84.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h85 : r85.val = sModNat q 154800 :=
  joinBlocks 227299 q 153000 1800 r84.val r85.val modulus h84 r85.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r86 : {v : ℕ // v = block 227299 q r85.val 1800} := by
  have h := Eq.refl (block 227299 q r85.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h86 : r86.val = sModNat q 156600 :=
  joinBlocks 227299 q 154800 1800 r85.val r86.val modulus h85 r86.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r87 : {v : ℕ // v = block 227299 q r86.val 1800} := by
  have h := Eq.refl (block 227299 q r86.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h87 : r87.val = sModNat q 158400 :=
  joinBlocks 227299 q 156600 1800 r86.val r87.val modulus h86 r87.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r88 : {v : ℕ // v = block 227299 q r87.val 1800} := by
  have h := Eq.refl (block 227299 q r87.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h88 : r88.val = sModNat q 160200 :=
  joinBlocks 227299 q 158400 1800 r87.val r88.val modulus h87 r88.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r89 : {v : ℕ // v = block 227299 q r88.val 1800} := by
  have h := Eq.refl (block 227299 q r88.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h89 : r89.val = sModNat q 162000 :=
  joinBlocks 227299 q 160200 1800 r88.val r89.val modulus h88 r89.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r90 : {v : ℕ // v = block 227299 q r89.val 1800} := by
  have h := Eq.refl (block 227299 q r89.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h90 : r90.val = sModNat q 163800 :=
  joinBlocks 227299 q 162000 1800 r89.val r90.val modulus h89 r90.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r91 : {v : ℕ // v = block 227299 q r90.val 1800} := by
  have h := Eq.refl (block 227299 q r90.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h91 : r91.val = sModNat q 165600 :=
  joinBlocks 227299 q 163800 1800 r90.val r91.val modulus h90 r91.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r92 : {v : ℕ // v = block 227299 q r91.val 1800} := by
  have h := Eq.refl (block 227299 q r91.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h92 : r92.val = sModNat q 167400 :=
  joinBlocks 227299 q 165600 1800 r91.val r92.val modulus h91 r92.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r93 : {v : ℕ // v = block 227299 q r92.val 1800} := by
  have h := Eq.refl (block 227299 q r92.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h93 : r93.val = sModNat q 169200 :=
  joinBlocks 227299 q 167400 1800 r92.val r93.val modulus h92 r93.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r94 : {v : ℕ // v = block 227299 q r93.val 1800} := by
  have h := Eq.refl (block 227299 q r93.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h94 : r94.val = sModNat q 171000 :=
  joinBlocks 227299 q 169200 1800 r93.val r94.val modulus h93 r94.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r95 : {v : ℕ // v = block 227299 q r94.val 1800} := by
  have h := Eq.refl (block 227299 q r94.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h95 : r95.val = sModNat q 172800 :=
  joinBlocks 227299 q 171000 1800 r94.val r95.val modulus h94 r95.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r96 : {v : ℕ // v = block 227299 q r95.val 1800} := by
  have h := Eq.refl (block 227299 q r95.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h96 : r96.val = sModNat q 174600 :=
  joinBlocks 227299 q 172800 1800 r95.val r96.val modulus h95 r96.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r97 : {v : ℕ // v = block 227299 q r96.val 1800} := by
  have h := Eq.refl (block 227299 q r96.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h97 : r97.val = sModNat q 176400 :=
  joinBlocks 227299 q 174600 1800 r96.val r97.val modulus h96 r97.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r98 : {v : ℕ // v = block 227299 q r97.val 1800} := by
  have h := Eq.refl (block 227299 q r97.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h98 : r98.val = sModNat q 178200 :=
  joinBlocks 227299 q 176400 1800 r97.val r98.val modulus h97 r98.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r99 : {v : ℕ // v = block 227299 q r98.val 1800} := by
  have h := Eq.refl (block 227299 q r98.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h99 : r99.val = sModNat q 180000 :=
  joinBlocks 227299 q 178200 1800 r98.val r99.val modulus h98 r99.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r100 : {v : ℕ // v = block 227299 q r99.val 1800} := by
  have h := Eq.refl (block 227299 q r99.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h100 : r100.val = sModNat q 181800 :=
  joinBlocks 227299 q 180000 1800 r99.val r100.val modulus h99 r100.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r101 : {v : ℕ // v = block 227299 q r100.val 1800} := by
  have h := Eq.refl (block 227299 q r100.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h101 : r101.val = sModNat q 183600 :=
  joinBlocks 227299 q 181800 1800 r100.val r101.val modulus h100 r101.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r102 : {v : ℕ // v = block 227299 q r101.val 1800} := by
  have h := Eq.refl (block 227299 q r101.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h102 : r102.val = sModNat q 185400 :=
  joinBlocks 227299 q 183600 1800 r101.val r102.val modulus h101 r102.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r103 : {v : ℕ // v = block 227299 q r102.val 1800} := by
  have h := Eq.refl (block 227299 q r102.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h103 : r103.val = sModNat q 187200 :=
  joinBlocks 227299 q 185400 1800 r102.val r103.val modulus h102 r103.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r104 : {v : ℕ // v = block 227299 q r103.val 1800} := by
  have h := Eq.refl (block 227299 q r103.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h104 : r104.val = sModNat q 189000 :=
  joinBlocks 227299 q 187200 1800 r103.val r104.val modulus h103 r104.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r105 : {v : ℕ // v = block 227299 q r104.val 1800} := by
  have h := Eq.refl (block 227299 q r104.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h105 : r105.val = sModNat q 190800 :=
  joinBlocks 227299 q 189000 1800 r104.val r105.val modulus h104 r105.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r106 : {v : ℕ // v = block 227299 q r105.val 1800} := by
  have h := Eq.refl (block 227299 q r105.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h106 : r106.val = sModNat q 192600 :=
  joinBlocks 227299 q 190800 1800 r105.val r106.val modulus h105 r106.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r107 : {v : ℕ // v = block 227299 q r106.val 1800} := by
  have h := Eq.refl (block 227299 q r106.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h107 : r107.val = sModNat q 194400 :=
  joinBlocks 227299 q 192600 1800 r106.val r107.val modulus h106 r107.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r108 : {v : ℕ // v = block 227299 q r107.val 1800} := by
  have h := Eq.refl (block 227299 q r107.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h108 : r108.val = sModNat q 196200 :=
  joinBlocks 227299 q 194400 1800 r107.val r108.val modulus h107 r108.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r109 : {v : ℕ // v = block 227299 q r108.val 1800} := by
  have h := Eq.refl (block 227299 q r108.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h109 : r109.val = sModNat q 198000 :=
  joinBlocks 227299 q 196200 1800 r108.val r109.val modulus h108 r109.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r110 : {v : ℕ // v = block 227299 q r109.val 1800} := by
  have h := Eq.refl (block 227299 q r109.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h110 : r110.val = sModNat q 199800 :=
  joinBlocks 227299 q 198000 1800 r109.val r110.val modulus h109 r110.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r111 : {v : ℕ // v = block 227299 q r110.val 1800} := by
  have h := Eq.refl (block 227299 q r110.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h111 : r111.val = sModNat q 201600 :=
  joinBlocks 227299 q 199800 1800 r110.val r111.val modulus h110 r111.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r112 : {v : ℕ // v = block 227299 q r111.val 1800} := by
  have h := Eq.refl (block 227299 q r111.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h112 : r112.val = sModNat q 203400 :=
  joinBlocks 227299 q 201600 1800 r111.val r112.val modulus h111 r112.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r113 : {v : ℕ // v = block 227299 q r112.val 1800} := by
  have h := Eq.refl (block 227299 q r112.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h113 : r113.val = sModNat q 205200 :=
  joinBlocks 227299 q 203400 1800 r112.val r113.val modulus h112 r113.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r114 : {v : ℕ // v = block 227299 q r113.val 1800} := by
  have h := Eq.refl (block 227299 q r113.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h114 : r114.val = sModNat q 207000 :=
  joinBlocks 227299 q 205200 1800 r113.val r114.val modulus h113 r114.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r115 : {v : ℕ // v = block 227299 q r114.val 1800} := by
  have h := Eq.refl (block 227299 q r114.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h115 : r115.val = sModNat q 208800 :=
  joinBlocks 227299 q 207000 1800 r114.val r115.val modulus h114 r115.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r116 : {v : ℕ // v = block 227299 q r115.val 1800} := by
  have h := Eq.refl (block 227299 q r115.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h116 : r116.val = sModNat q 210600 :=
  joinBlocks 227299 q 208800 1800 r115.val r116.val modulus h115 r116.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r117 : {v : ℕ // v = block 227299 q r116.val 1800} := by
  have h := Eq.refl (block 227299 q r116.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h117 : r117.val = sModNat q 212400 :=
  joinBlocks 227299 q 210600 1800 r116.val r117.val modulus h116 r117.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r118 : {v : ℕ // v = block 227299 q r117.val 1800} := by
  have h := Eq.refl (block 227299 q r117.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h118 : r118.val = sModNat q 214200 :=
  joinBlocks 227299 q 212400 1800 r117.val r118.val modulus h117 r118.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r119 : {v : ℕ // v = block 227299 q r118.val 1800} := by
  have h := Eq.refl (block 227299 q r118.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h119 : r119.val = sModNat q 216000 :=
  joinBlocks 227299 q 214200 1800 r118.val r119.val modulus h118 r119.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r120 : {v : ℕ // v = block 227299 q r119.val 1800} := by
  have h := Eq.refl (block 227299 q r119.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h120 : r120.val = sModNat q 217800 :=
  joinBlocks 227299 q 216000 1800 r119.val r120.val modulus h119 r120.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r121 : {v : ℕ // v = block 227299 q r120.val 1800} := by
  have h := Eq.refl (block 227299 q r120.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h121 : r121.val = sModNat q 219600 :=
  joinBlocks 227299 q 217800 1800 r120.val r121.val modulus h120 r121.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r122 : {v : ℕ // v = block 227299 q r121.val 1800} := by
  have h := Eq.refl (block 227299 q r121.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h122 : r122.val = sModNat q 221400 :=
  joinBlocks 227299 q 219600 1800 r121.val r122.val modulus h121 r122.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r123 : {v : ℕ // v = block 227299 q r122.val 1800} := by
  have h := Eq.refl (block 227299 q r122.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h123 : r123.val = sModNat q 223200 :=
  joinBlocks 227299 q 221400 1800 r122.val r123.val modulus h122 r123.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r124 : {v : ℕ // v = block 227299 q r123.val 1800} := by
  have h := Eq.refl (block 227299 q r123.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h124 : r124.val = sModNat q 225000 :=
  joinBlocks 227299 q 223200 1800 r123.val r124.val modulus h123 r124.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r125 : {v : ℕ // v = block 227299 q r124.val 1800} := by
  have h := Eq.refl (block 227299 q r124.val 1800)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h125 : r125.val = sModNat q 226800 :=
  joinBlocks 227299 q 225000 1800 r124.val r125.val modulus h124 r125.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private def r126 : {v : ℕ // v = block 227299 q r125.val 497} := by
  have h := Eq.refl (block 227299 q r125.val 497)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h126 : r126.val = sModNat q 227297 :=
  joinBlocks 227299 q 226800 497 r125.val r126.val modulus h125 r126.property

theorem check : ¬ (2^227299-1 : ℕ).Prime :=
  nonzero 227299 227297 q r126.val (by decide) (by decide) modulus h126 (by decide +kernel)

end M227299

end A243957Certificate

open OMA.S_oeis_a243957

private theorem divisor (n d : ℕ) (lo : 1 < d) (hi : d < 2^n-1)
    (hd : d ∣ (2^n-1)) : ¬ (2^n-1).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h
  · exact lo.ne' h
  · exact hi.ne h

-- The 50 indices from 39 through 333 give just 18 possible prime exponents.
set_option maxRecDepth 4096 in
private theorem sieve (n : ℕ) (hl : 36 < n) (hu : n ≤ 336) (hr : n % 6 = 3)
    (hp : (f n).Prime) :
    f n ∈ ([5647,8599,14107,16231,52951,65371,79087,88951,94099,99391,104827,116131,153499,160231,167107,196051,227299,243787] : List ℕ) := by
  have h : (List.range' 39 50 6).all (fun t =>
      decide (f t ∈ ([5647,8599,14107,16231,52951,65371,79087,88951,94099,99391,104827,116131,153499,160231,167107,196051,227299,243787] : List ℕ) ∨
        (List.range' 2 499).any (fun d => decide (d < f t ∧ d ∣ f t)) = true)) = true := by
    decide +kernel
  have hn : n ∈ List.range' 39 50 6 :=
    List.mem_range'.mpr ⟨n / 6 - 6, by omega, by omega⟩
  rcases of_decide_eq_true (List.all_eq_true.mp h n hn) with he | he
  · exact he
  obtain ⟨d, hd, hh⟩ := List.any_eq_true.mp he
  obtain ⟨h₁, h₂⟩ := of_decide_eq_true hh
  have h₃ := (List.mem_range'_1.mp hd).1
  rcases hp.eq_one_or_self_of_dvd d h₂ with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a243957_R2_H2_R1.H1 := by
  intro n hl hu hr hp
  have h := sieve n hl hu hr hp
  generalize f n = p at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact divisor 5647 29344601623139452340102540734183 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 8599 85991 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 14107 11765239 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 16231 259697 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 52951 82179953 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 65371 3405925666590970111 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 79087 790871 (by decide) (by decide +kernel) (by decide +kernel)
  · exact A243957Certificate.M88951.check
  · exact divisor 94099 7716119 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 99391 429369121 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 104827 49687999 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 116131 106138504402678918903 (by decide) (by decide +kernel) (by decide +kernel)
  · exact A243957Certificate.M153499.check
  · exact divisor 160231 1602311 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 167107 333441631447 (by decide) (by decide +kernel) (by decide +kernel)
  · exact divisor 196051 5145514451694917367194977 (by decide) (by decide +kernel) (by decide +kernel)
  · exact A243957Certificate.M227299.check
  · exact divisor 243787 2241953439328490047 (by decide) (by decide +kernel) (by decide +kernel)
