import OMAReductions.R_OeisA182510_conjecture2_R2
import Mathlib

-- Reduction OeisA182510.conjecture2.R2.H2.R1 of step OeisA182510.conjecture2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA182510_conjecture2_R2_H2_R1

/- The two open estimates concern finite tables of bits. In both
tables E is the digit row and B is the borrow row. Reading B from the
parities in three consecutive columns makes the rule for generating
the next row a local majority rule.

The first estimate concerns the number of columns that can contain
zeros. The second concerns a count on the last row alone. We prove
the bridge to the signed recurrence, including the period and lift,
the bound on the height needed to read the signs, the four-bit block
formula and the restriction to the beginnings of runs. -/

open OeisA182510

/-- Start with an all-zero borrow row B.
In any row the parity formula for B and the two starting bits give
the remaining bits of E successively. A majority of three bits gives
the next B. Both translation rules are available for this construction.

Start with three positions, then at row d keep each position
with bit zero and add its translate by 3 * 2^d if the translated
bit is zero and the position stays in range. At arbitrarily large
scales r, at most twelve candidates survive 3r rows. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ r ≥ K+1,
    let W := 4^r
    let H := 3*r
    ∀ E F : ℕ → ℕ → ℤ,
    let B (d n : ℕ) := (E d n + E d (n+1) + E d (n+2) + ((n : ℤ)+2)/2^d)%2
    (∀ d ≤ H, ∀ n < W+2, E d n = 0 ∨ E d n = 1) →
    (∀ d ≤ H, E d 0 = 0 ∧ E d 1 = (if d = 0 then 1 else 0)) →
    (∀ n < W, B 0 n = 0) →
    (∀ d < H, ∀ n < W,
      B (d+1) n = if 2 ≤ E d n + E d (n+2) + B d n then 1 else 0) →
    (∀ d ≤ H, ∀ n, n + 3 * 2^d < W → B d (n + 3 * 2^d) = B d n) →
    (∀ d < H, (F d 0 + F d 1 + F d 2)%2 = 1 ∧
      ∀ n < W, (F d n = 0 ∨ F d n = 1) ∧ (n+3 < W → F d (n+3) = F d n) ∧
        (n + 3 * 2^d < W → E d (n + 3 * 2^d) = (E d n + F d n)%2)) →
    ∀ S : ℕ → Finset ℕ, S 0 = Finset.range 3 →
    (∀ d < H, S (d+1) =
       ((S d).filter (fun t => E d t = 0)) ∪
       (((S d).filter (fun t => t + 3 * 2^d < W ∧ E d t = F d t)).image
         (fun t => t + 3 * 2^d))) →
    (S H).card ≤ 12

/-- On the last row of a doubled-height table, score successive blocks
of six by subtracting the weighted sum of their first four bits from
three. In the upper half of each sufficiently large window test only
the endpoint and the first gain in each run of gains, ignoring ties. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ D ≥ K,
    let W := 2^D
    let H := D+D
    ∀ E : ℕ → ℕ → ℤ,
    let B (d n : ℕ) := (E d n + E d (n+1) + E d (n+2) + ((n : ℤ)+2)/2^d)%2
    (∀ d ≤ H, ∀ n < W+2, E d n = 0 ∨ E d n = 1) →
    (∀ d ≤ H, E d 0 = 0 ∧ E d 1 = (if d = 0 then 1 else 0)) →
    (∀ n < W, B 0 n = 0) →
    (∀ d < H, ∀ n < W,
      B (d+1) n = if 2 ≤ E d n + E d (n+2) + B d n then 1 else 0) →
    (∀ d ≤ H, ∀ n, n + 3 * 2^d < W → B d (n + 3 * 2^d) = B d n) →
    (∀ d < H, ∃ f : ℕ → ℤ, (f 0 + f 1 + f 2)%2 = 1 ∧
      ∀ n, n + 3 * 2^d < W → f (n+3) = f n ∧ E d (n + 3 * 2^d) = (E d n + f n)%2) →
    (∀ n, n+2 < W → E H n + E H (n+2) = E H (n+1) + B H n) →
    let gain (j : ℕ) := 3 - B H (6*j) - 2*B H (6*j+1) - 2*B H (6*j+2) - B H (6*j+3)
    ∀ j : ℕ, W < 2*(6*j) → 6*j ≤ W →
      (W < 6*(j+1) ∨ (0 < gain j ∧ ∀ k : ℕ, W < 2*(6*k) → k < j → 0 < gain k →
        ∃ u, k < u ∧ u < j ∧ gain u < 0)) → 8 ≤ ∑ t ∈ Finset.range j, gain t

section PeriodLifting

variable {d : ℕ}

/- The sign test and the zero test need different information. For a window
of length 2^d we read each six-term score from just four borrow bits
at height 2d. We will count zeros separately using a tree whose
branching is controlled by the change in a row over a period.

Changing the inputs by multiples of 2^d changes the next bit
of their XOR by the sum of the two changes at that bit. -/
private lemma bit_shift (c : Bool) (x u : ℤ) : Int.bit c x + 2*u = Int.bit c (x+u) := by
  simp only [Int.bit_val]
  ring

private lemma xor_parity (x y : ℤ) : Int.xor x y ≡ x+y [ZMOD 2] := by
  induction x using Int.bitCasesOn with
  | _ b u =>
    induction y using Int.bitCasesOn with
    | _ c v =>
      rw [Int.lxor_bit]
      unfold Int.ModEq
      cases b <;> cases c <;> simp only [Int.bit_val] <;> simp
      omega

private lemma xor_shift (d : ℕ) (x y u v : ℤ) :
    Int.xor (x+2^d*u) (y+2^d*v) ≡ Int.xor x y + 2^d*(u+v) [ZMOD 2*2^d] := by
  induction d generalizing x y with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    have h := (xor_parity x y).add (Int.ModEq.refl (n:=2) (u+v))
    have z := xor_parity (x+u) (y+v)
    rw [show x + u + (y + v) = x + y + (u+v) by ring] at z
    exact z.trans h.symm
  | succ d ih =>
    induction x using Int.bitCasesOn with
    | _ b X =>
      induction y using Int.bitCasesOn with
      | _ c Y =>
        rw [pow_succ', mul_assoc 2 (2^d) u, mul_assoc 2 (2^d) v,
          bit_shift, bit_shift, Int.lxor_bit, Int.lxor_bit]
        obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp (ih X Y)
        apply Int.modEq_iff_dvd.mpr
        refine ⟨w, ?_⟩
        simp only [Int.bit_val]
        linear_combination 2*hw

private def jump (d : ℕ) := 3*2^d
private def modsize (d : ℕ) : ℤ := 2^d
private def err (d n : ℕ) := a (n+jump d) - a n
private def repeats (d : ℕ) : Prop := ∀ n, modsize d ∣ err d n

private lemma jump_val (d : ℕ) : (jump d : ℤ) = 3*modsize d := by simp [jump, modsize]

private lemma recur (n : ℕ) : a (n+2) = Int.xor (a (n+1)) ((n : ℤ)+2) - a n := rfl

/- Assume a period of 3 * 2^d modulo 2^d. Subtract the recurrence from
its translate. Modulo 2^(d+1) the error repeats after three indices,
so two consecutive periods lift to a period at the next modulus. -/
private lemma err_step (h : repeats d) (n : ℕ) :
    err d (n+2) ≡ err d (n+1) + 3*modsize d - err d n [ZMOD 2*modsize d] := by
  obtain ⟨u, hu⟩ := h (n+1)
  have z : a (n+jump d+1) = a (n+1)+modsize d*u := by
    unfold err at hu
    rw [show n+jump d+1 = n+1+jump d by omega]
    omega
  have e : ((n+jump d : ℕ) : ℤ)+2 = ((n : ℤ)+2)+modsize d*3 := by
    rw [Nat.cast_add, jump_val]
    ring
  have w := xor_shift d (a (n+1)) ((n : ℤ)+2) u 3
  change _ ≡ _ [ZMOD 2*modsize d] at w
  have p : (2:ℤ)^d = modsize d := rfl
  rw [p] at w
  rw [hu, err, show n+2+jump d = n+jump d+2 by omega, recur, recur, z, e]
  unfold err
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp w
  apply Int.modEq_iff_dvd.mpr
  exact ⟨v, by linear_combination hv⟩

private lemma err_three (h : repeats d) (n : ℕ) :
    err d (n+3) ≡ err d n [ZMOD 2*modsize d] := by
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp (err_step h n)
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp (err_step h (n+1))
  obtain ⟨k, hk⟩ := h n
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v+w+k-3, ?_⟩
  linear_combination hv + hw + 2*hk

private lemma err_many (h : repeats d) (n r : ℕ) :
    err d (n+3*r) ≡ err d n [ZMOD 2*modsize d] := by
  induction r with
  | zero => exact Int.ModEq.refl _
  | succ r ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact (err_three h _).trans ih

private lemma period (d : ℕ) : repeats d := by
  induction d with
  | zero => intro n; simp [modsize]
  | succ d ih =>
    intro n
    have j : jump (d+1) = jump d+jump d := by unfold jump; rw [pow_succ]; omega
    have s : modsize (d+1) = 2*modsize d := pow_succ' _ _
    have b := err_many ih n (2^d)
    change err d (n+jump d) ≡ _ [ZMOD 2*modsize d] at b
    obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp b
    obtain ⟨k, hk⟩ := ih n
    rw [s, err, j, ← add_assoc]
    unfold err at hu hk
    refine ⟨k-u, ?_⟩
    linear_combination 2*hk - hu

end PeriodLifting

/- Split both inputs into a short unsigned remainder and an arbitrary
signed quotient. All divisions below use Euclidean remainders. -/
private lemma xor_split (d : ℕ) (x y u v : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lx : x < 2^d) (ly : y < 2^d) :
    Int.xor (x + 2^d*u) (y + 2^d*v) = Int.xor x y + 2^d*Int.xor u v := by
  induction d generalizing x y with
  | zero =>
    rw [pow_zero] at lx ly
    have ex : x = 0 := by omega
    have ey : y = 0 := by omega
    subst x y
    simp [Int.xor]
  | succ d ih =>
    induction x using Int.bitCasesOn with
    | _ b X =>
      induction y using Int.bitCasesOn with
      | _ c Y =>
        rw [pow_succ'] at lx ly ⊢
        rw [mul_assoc 2 (2^d) u, mul_assoc 2 (2^d) v, bit_shift, bit_shift,
          Int.lxor_bit, Int.lxor_bit]
        simp only [Int.bit_val] at hx hy lx ly
        have e := ih X Y (by cases b <;> simp_all; omega)
          (by cases c <;> simp_all; omega)
          (by cases b <;> simp_all; omega) (by cases c <;> simp_all; omega)
        rw [e, Int.bit_val, Int.bit_val]
        ring

private lemma xor_zero_right (x : ℤ) : Int.xor x 0 = x := by cases x <;> simp [Int.xor]

private lemma size_pos (d : ℕ) : 0 < modsize d := by unfold modsize; positivity

private lemma xor_small (d : ℕ) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lx : x < 2^d) (ly : y < 2^d) : 0 ≤ Int.xor x y ∧ Int.xor x y < 2^d := by
  induction d generalizing x y with
  | zero =>
    rw [pow_zero] at lx ly
    rw [show x = 0 by omega, show y = 0 by omega, xor_zero_right, pow_zero]
    omega
  | succ d ih =>
    induction x using Int.bitCasesOn with
    | _ b X =>
      induction y using Int.bitCasesOn with
      | _ c Y =>
        rw [pow_succ'] at lx ly ⊢
        simp only [Int.bit_val] at hx hy lx ly
        have e := ih X Y (by cases b <;> simp_all; omega) (by cases c <;> simp_all; omega)
          (by cases b <;> simp_all; omega) (by cases c <;> simp_all; omega)
        rw [Int.lxor_bit, Int.bit_val]
        cases b <;> cases c <;> simp <;> omega

private def low (d n : ℕ) := a n % modsize d
private def high (d n : ℕ) := a n / modsize d
private def borrow (d n : ℕ) : ℤ := if modsize d ≤ low d n + low d (n+2) then 1 else 0
private def digit (d n : ℕ) : ℤ := high d n % 2
private def mask (d n : ℕ) : ℤ := ((n : ℤ)+2) / modsize d

private lemma combine (d n : ℕ) : low d n + modsize d * high d n = a n :=
  Int.emod_add_mul_ediv _ _

private lemma low_pos (d n : ℕ) : 0 ≤ low d n := Int.emod_nonneg _ (size_pos d).ne'
private lemma low_lt (d n : ℕ) : low d n < modsize d := Int.emod_lt_of_pos _ (size_pos d)

/- The two remainders on the left add to the low XOR plus either
zero or one copy of the modulus. The quotient equation records
this extra copy as a borrow from the next column. -/
private lemma high_step (d n : ℕ) :
    high d (n+2) + high d n + borrow d n = Int.xor (high d (n+1)) (mask d n) := by
  let y := ((n : ℤ)+2) % modsize d
  have small := xor_small d (low d (n+1)) y (low_pos d _) (Int.emod_nonneg _ (size_pos d).ne')
    (low_lt d _) (Int.emod_lt_of_pos _ (size_pos d))
  have z := xor_split d (low d (n+1)) y (high d (n+1)) (mask d n)
    (low_pos d _) (Int.emod_nonneg _ (size_pos d).ne') (low_lt d _)
      (Int.emod_lt_of_pos _ (size_pos d))
  change Int.xor (low d (n+1)+modsize d*high d (n+1)) (y+modsize d*mask d n) =
    Int.xor (low d (n+1)) y + modsize d*Int.xor (high d (n+1)) (mask d n) at z
  rw [combine, show y+modsize d*mask d n = (n : ℤ)+2 from Int.emod_add_mul_ediv _ _] at z
  let v := Int.xor (low d (n+1)) y
  let q := Int.xor (high d (n+1)) (mask d n) - (high d (n+2)+high d n)
  have e : modsize d * q = low d n + low d (n+2) - v := by
    unfold v q
    linear_combination -(combine d (n+2)) - (combine d n) - (recur n) - z
  have p := size_pos d
  have v1 : 0 ≤ v := small.1
  have v2 : v < modsize d := small.2
  have lo : 0 ≤ q := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) p.le
    have := low_pos d n
    have := low_pos d (n+2)
    omega
  have hi : q ≤ 1 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ q by omega) p.le
    have := low_lt d n
    have := low_lt d (n+2)
    omega
  have h : q = borrow d n := by
    rcases (show q = 0 ∨ q = 1 by omega) with t|t <;>
      rw [t] at e ⊢ <;> simp only [mul_zero, mul_one] at e <;> unfold borrow <;> split <;> omega
  unfold q at h
  omega

private lemma high_two (d n : ℕ) : high d n = digit d n + 2 * high (d+1) n := by
  have e : high (d+1) n = high d n / 2 := by
    unfold high modsize
    rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]
  rw [e, digit, Int.emod_add_mul_ediv]

private lemma mask_two (d n : ℕ) : mask d n = (mask d n)%2 + 2 * mask (d+1) n := by
  have e : mask (d+1) n = mask d n / 2 := by
    unfold mask modsize
    rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]
  rw [e, Int.emod_add_mul_ediv]

private lemma xor_two_bits (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a1 : x < 2) (b : y < 2) :
    Int.xor x y = (x+y)%2 := by
  have e := xor_parity x y
  have s := xor_small 1 x y hx hy (by rw [pow_one]; omega) (by rw [pow_one]; omega)
  unfold Int.ModEq at e
  rw [pow_one] at s
  omega

/- Compare quotient equations at neighboring bit positions.
The lowest bit of the XOR is the parity of the two lowest bits. -/
private lemma columns (d n : ℕ) :
    digit d (n+2) + digit d n + borrow d n =
      (digit d (n+1) + mask d n)%2 + 2*borrow (d+1) n := by
  have e := xor_split 1 (digit d (n+1)) (mask d n%2) (high (d+1) (n+1))
    (mask (d+1) n) (by unfold digit; omega) (by omega)
    (by rw [pow_one]; unfold digit; omega) (by rw [pow_one]; omega)
  rw [pow_one, ← high_two, ← mask_two,
    xor_two_bits (digit d (n+1)) (mask d n%2) (by unfold digit; omega) (by omega)
    (by unfold digit; omega) (by omega),
    show (digit d (n+1)+mask d n%2)%2 = (digit d (n+1)+mask d n)%2 by omega] at e
  linear_combination high_step d n - 2*high_step (d+1) n - high_two d n - high_two d (n+2) + e

private lemma low_period (d n : ℕ) : low d (n + jump d) = low d n := by
  have h := period d n
  exact (Int.modEq_iff_dvd.mpr h).symm

private lemma borrow_period (d n : ℕ) : borrow d (n+jump d) = borrow d n := by
  unfold borrow
  rw [show n+jump d+2 = n+2+jump d by omega, low_period, low_period]

private lemma borrow_zero (n : ℕ) : borrow 0 n = 0 := by simp [borrow, low, modsize]
private lemma first_bit (d : ℕ) : digit d 0 = 0 := by simp [digit, high, a]
private lemma next_bit (d : ℕ) : digit d 1 = if d = 0 then 1 else 0 := by
  unfold digit high
  rw [show a 1 = 1 by rfl]
  cases d with
  | zero => decide
  | succ d =>
    have h : 1 < modsize (d+1) := by unfold modsize; exact one_lt_pow₀ (by decide) (by omega)
    rw [Int.ediv_eq_zero_of_lt (by decide) h]
    simp

private lemma high_zero (d : ℕ) : high d 0 = 0 := by simp [high, a]
private lemma high_one (d : ℕ) (hd : 2 ≤ d) : high d 1 = 0 := by
  apply Int.ediv_eq_zero_of_lt
  · decide
  · change 1 < (2:ℤ)^d
    exact one_lt_pow₀ (by decide) (by omega)

private lemma initial_pair_end (d : ℕ) (hd : 2 ≤ d) : high d 2 = 0 := by
  have s : (2 : ℤ)^2 ≤ (2:ℤ)^d := pow_le_pow_right₀ (by decide) hd
  change (3:ℤ)/2^d = 0
  apply Int.ediv_eq_zero_of_lt (by decide)
  norm_num at s
  omega

private lemma borrow_bits (d n : ℕ) : borrow d n = 0 ∨ borrow d n = 1 := by
  unfold borrow
  split <;> simp
private lemma digit_bits (d n : ℕ) : digit d n = 0 ∨ digit d n = 1 := by unfold digit; omega

/- Inside the window the mask has zero quotient. Eliminating the
middle two terms shows that the high parts three places apart
sum to the negative of two adjacent borrow bits. -/
private lemma high_short (d n : ℕ) (h : (n : ℤ)+2 < modsize d) :
    high d (n+2) + high d n + borrow d n = high d (n+1) := by
  rw [high_step, mask, Int.ediv_eq_zero_of_lt (by omega) h, xor_zero_right]

private def gap (b : ℕ → ℤ) (n : ℕ) := b n + b (n+1)

private lemma high_pair (d n : ℕ) (h : (n : ℤ)+3 < modsize d) :
    high d (n+3) = -high d n - gap (borrow d) n := by
  have p := high_short d n (by omega)
  have q := high_short d (n+1) (by omega)
  unfold gap
  rw [show n+1+2 = n+3 by omega, show n+1+1 = n+2 by omega] at q
  linear_combination p + q

/- The three-step jump bounds the magnitude of the quotient by
the index. One more division by 2^d then leaves only 0 and -1. -/
private lemma quotient_bound (d : ℕ) (hd : 2 ≤ d) (n : ℕ)
    (h : (n : ℤ) < modsize d) : -(n : ℤ) ≤ high d n ∧ high d n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · interval_cases n
      · rw [high_zero]
        omega
      · rw [high_one d hd]
        omega
      · rw [initial_pair_end d hd]
        omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [Nat.add_comm 3 t] at h ⊢
    have v := ih t (by omega) (by omega)
    have p := high_pair d t (by omega)
    have e := borrow_bits d t
    have f := borrow_bits d (t+1)
    unfold gap at p
    omega

private lemma double_high (d : ℕ) (hd : 2 ≤ d) (t : ℕ)
    (h : (t : ℤ) < modsize d) :
    high (d+d) t = -1 ∨ high (d+d) t = 0 := by
  have eq : high (d+d) t = high d t / modsize d := by
    unfold high modsize
    rw [pow_add, Int.ediv_ediv_of_nonneg (by positivity)]
  rw [eq]
  have b := quotient_bound d hd t h
  have lo : -1 ≤ high d t / modsize d := by
    rw [Int.le_ediv_iff_mul_le (size_pos d), neg_one_mul]
    omega
  have hi : high d t / modsize d < 1 := by
    rw [Int.ediv_lt_iff_lt_mul (size_pos d), one_mul]
    omega
  omega

/- Count zero as positive for now. At double height the quotient
determines the score by a linear expression. -/
private def score (x : ℤ) := if x < 0 then (-1 : ℤ) else 1

private lemma score_high (d t : ℕ) : score (a t) = score (high d t) := by
  have c := combine d t
  have p := size_pos d
  have e : a t < 0 ↔ high d t < 0 := by
    constructor
    · intro f
      by_contra! nn
      have u := mul_nonneg p.le nn
      have v := low_pos d t
      omega
    · intro f
      have u := mul_le_mul_of_nonneg_left (show high d t ≤ -1 by omega) p.le
      have v := low_lt d t
      omega
  simp only [score, e]

private lemma stable_score (d : ℕ) (hd : 2 ≤ d) (t : ℕ)
    (h : (t : ℤ) < modsize d) : score (a t) = 1 + 2*high (d+d) t := by
  rw [score_high (d+d)]
  rcases double_high d hd t h with e|e <;> rw [e] <;> decide

private lemma pair_score (d : ℕ) (hd : 2 ≤ d) (t : ℕ)
    (h : (t : ℤ)+3 < modsize d) :
    score (a t) + score (a (t+3)) = 2*(1-gap (borrow (d+d)) t) := by
  rw [stable_score d hd t (by omega), stable_score d hd (t+3) (by omega)]
  have le : modsize d ≤ modsize (d+d) :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : d ≤ d+d)
  rw [high_pair (d+d) t (by omega)]
  ring

open Finset

private def mass (n : ℕ) : ℤ := ∑ t ∈ range n, score (a t)
private def zeros (n : ℕ) := ((range n).filter (fun t => a t = 0)).card
private def excess (n : ℕ) : ℤ :=
  (((range n).filter (fun t => 0 < a t)).card : ℤ) -
    (((range n).filter (fun t => a t < 0)).card : ℤ)

private lemma mass_step (n : ℕ) : mass (n+1) = mass n + score (a n) := Finset.sum_range_succ _ _

private lemma mass_count (n : ℕ) : mass n = excess n + zeros n := by
  induction n with
  | zero => simp [mass, excess, zeros]
  | succ n ih =>
    rw [mass_step, ih]
    unfold excess zeros score
    rcases lt_trichotomy (a n) 0 with hn|hn|hn
    · have hp := not_lt.mpr hn.le
      simp [range_add_one, filter_insert, hn, hp, hn.ne]
      omega
    · simp [range_add_one, filter_insert, hn]
      omega
    · have hu := not_lt.mpr hn.le
      simp [range_add_one, filter_insert, hn, hu, hn.ne']
      omega

/- Pair indices i and i+3 for i = 0, 1, 2. Adding the three adjacent
borrow sums gives weights 1, 2, 2, 1. The result is half the total
score of this block. -/
private def gain (b : ℕ → ℤ) (j : ℕ) : ℤ :=
  3 - b (6*j) - 2*b (6*j+1) - 2*b (6*j+2) - b (6*j+3)

private def tally (b : ℕ → ℤ) (j : ℕ) : ℤ := ∑ u ∈ range j, gain b u

private lemma mass_six (n : ℕ) : mass (n+6) = mass n +
    ∑ i ∈ range 3, (score (a (n+i)) + score (a (n+i+3))) := by
  rw [show n+6 = n+5+1 by omega, mass_step, show n+5 = n+4+1 by omega, mass_step,
    show n+4 = n+3+1 by omega, mass_step, show n+3 = n+2+1 by omega, mass_step,
    show n+2 = n+1+1 by omega, mass_step, mass_step]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [Nat.add_zero, zero_add, show n+1+3 = n+4 by omega, show n+2+3 = n+5 by omega]
  ring

private lemma block_tally (d : ℕ) (hd : 2 ≤ d) (j : ℕ)
    (hj : ((6*j : ℕ) : ℤ) ≤ modsize d) :
    mass (6*j) = 2*tally (borrow (d+d)) j := by
  induction j with
  | zero => simp [tally, mass]
  | succ j ih =>
    rw [Nat.mul_succ, mass_six, ih (by omega)]
    unfold tally
    rw [sum_range_succ _ j, mul_add]
    congr 1
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    rw [Nat.add_zero, pair_score d hd (6*j) (by omega),
        pair_score d hd (6*j+1) (by omega), pair_score d hd (6*j+2) (by omega)]
    unfold gap gain
    rw [show 6*j+1+1 = 6*j+2 by omega, show 6*j+2+1 = 6*j+3 by omega]
    ring

private lemma mass_lower (n k : ℕ) : mass n - k ≤ mass (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, mass_step]
    unfold score
    split <;> omega

private lemma mass_upper (n k : ℕ) : mass (n+k) ≤ mass n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, mass_step]
    unfold score
    split <;> omega

/- Every prefix length lies within three of a multiple of six. A
margin of four on those multiples gives a strict inequality. -/
private lemma interpolate {L : ℤ} {J : ℕ} (h : ∀ j ≥ J, L+4 ≤ mass (6*j))
    (n : ℕ) (hn : 6*J ≤ n) : L < mass n := by
  let t := n / 6
  have ht : J ≤ t := by unfold t; omega
  have h0 : 6*t ≤ n := by unfold t; omega
  have h1 : n < 6*(t+1) := by unfold t; omega
  by_cases u : n ≤ 6*t+3
  · have e := mass_lower (6*t) (n-6*t)
    rw [Nat.add_sub_of_le h0] at e
    exact lt_of_lt_of_le (by have := h t ht; omega) e
  · have e := mass_upper n (6*(t+1)-n)
    rw [Nat.add_sub_of_le h1.le] at e
    have := h (t+1) (by omega)
    omega

/- The bit by which a translated row changes is periodic modulo
three. The inhomogeneous term in the recurrence makes the sum
over the three residues odd. -/
private def phase (d n : ℕ) : ℤ := err d n / modsize d % 2

private lemma scaled_err (d n : ℕ) :
    err d n = modsize d * (err d n / modsize d) :=
  (Int.mul_ediv_cancel' (period d n)).symm

private lemma phase_three (d n : ℕ) : phase d (n+3) = phase d n := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (err_three (period d) n)
  have e : err d n / modsize d - err d (n+3) / modsize d = 2*t := by
    apply mul_left_cancel₀ (size_pos d).ne'
    rw [mul_sub, ← scaled_err, ← scaled_err]
    linear_combination ht
  unfold phase
  omega

private lemma phase_toggle (d n : ℕ) :
    digit d (n+jump d) = (digit d n + phase d n)%2 := by
  have e : a (n+jump d) = a n + modsize d * (err d n / modsize d) := by
    have h := scaled_err d n
    unfold err at *
    omega
  unfold digit high phase
  rw [e, Int.add_mul_ediv_left _ _ (size_pos d).ne']
  omega

private lemma phase_odd (d : ℕ) : (phase d 0 + phase d 1 + phase d 2)%2 = 1 := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (err_step (period d) 0)
  have e : err d 1 / modsize d + 3 - err d 0 / modsize d - err d 2 / modsize d = 2*t := by
    apply mul_left_cancel₀ (size_pos d).ne'
    rw [mul_sub, mul_sub, mul_add, ← scaled_err, ← scaled_err, ← scaled_err]
    linear_combination ht
  unfold phase
  omega

private lemma zero_low (d t : ℕ) : low d t = 0 ↔ ∀ i < d, digit i t = 0 := by
  induction d with
  | zero => simp [low, modsize]
  | succ d ih =>
    have s : modsize (d+1) = 2*modsize d := pow_succ' _ _
    have e : low (d+1) t = low d t + modsize d * digit d t := by
      have h := combine (d+1) t
      rw [s] at h
      have k := combine d t
      rw [high_two d t] at k
      linear_combination h-k
    rw [e, Nat.forall_lt_succ_right, ← ih]
    have lo := low_pos d t
    have p := size_pos d
    rcases digit_bits d t with h|h <;> rw [h] <;> simp
    omega

/- After d rows, store only positions with vanishing low d bits in
one period, cropped to the window. The next period consists of a
copy and a translate, so each surviving index has at most two children. -/
private def survivors (W d : ℕ) := (range (min W (jump d))).filter (fun n => low d n = 0)

private lemma mem_survivors {n W d : ℕ} :
    n ∈ survivors W d ↔ n < W ∧ n < jump d ∧ low d n = 0 := by
  simp only [survivors, mem_filter, mem_range, lt_min_iff, and_assoc]

private lemma survivors_start (W : ℕ) (hw : 3 ≤ W) : survivors W 0 = range 3 := by
  simp [survivors, jump, low, modsize, min_eq_right hw]

private lemma zero_step (d n : ℕ) : low (d+1) n = 0 ↔ low d n = 0 ∧ digit d n = 0 := by
  rw [zero_low, zero_low, Nat.forall_lt_succ_right]

private lemma flip_test (d n : ℕ) :
    digit d (n+jump d) = 0 ↔ digit d n = phase d n := by
  rw [phase_toggle]
  have h := digit_bits d n
  have u : phase d n = 0 ∨ phase d n = 1 := by unfold phase; omega
  omega

private lemma survivors_next (W d : ℕ) :
    survivors W (d+1) =
      ((survivors W d).filter (fun t => digit d t = 0)) ∪
      (((survivors W d).filter (fun t => t+jump d < W ∧ digit d t = phase d t)).image
        (fun t => t+jump d)) := by
  have j : jump (d+1) = jump d+jump d := by unfold jump; rw [pow_succ]; omega
  ext n
  rw [mem_survivors, j, zero_step, mem_union, mem_filter, mem_survivors, mem_image]
  constructor
  · rintro ⟨nw, nj, hn, zn⟩
    by_cases l : n < jump d
    · exact Or.inl ⟨⟨nw, l, hn⟩, zn⟩
    · right
      let x := n-jump d
      have e : x+jump d = n := by unfold x; omega
      refine ⟨x, ?_, e⟩
      rw [mem_filter, mem_survivors, e, ← flip_test, ← low_period d x, e]
      exact ⟨⟨by omega, by omega, hn⟩, nw, zn⟩
  · rintro (⟨⟨nw, nj, hn⟩, zn⟩|⟨x, hx, rfl⟩)
    · exact ⟨nw, by omega, hn, zn⟩
    · rw [mem_filter, mem_survivors] at hx
      exact ⟨hx.2.1, by omega, (low_period d x).trans hx.1.2.2, (flip_test d x).mpr hx.2.2⟩

private lemma survives_zero (r n : ℕ) (h : n ≤ 4^r) :
    zeros n ≤ (survivors (4^r) (3*r)).card := by
  have v : 4^r ≤ jump (3*r) := by
    have u : (4:ℕ)^r ≤ (2^3)^r := Nat.pow_le_pow_left (by decide) _
    rw [← pow_mul] at u
    unfold jump
    omega
  apply card_le_card
  intro t ht
  obtain ⟨a1, a2⟩ := mem_filter.mp ht
  have tn := mem_range.mp a1
  exact mem_survivors.mpr ⟨by omega, by omega, by simp [low, a2]⟩


private lemma row_shift (H W d : ℕ) (_ : d < H) :
    ∃ f : ℕ → ℤ, (f 0 + f 1 + f 2)%2 = 1 ∧
      ∀ n, n + 3 * 2^d < W → f (n+3) = f n ∧ digit d (n + 3 * 2^d) = (digit d n + f n)%2 :=
  ⟨phase d, phase_odd d, fun n _ => ⟨phase_three d n, phase_toggle d n⟩⟩

/- The borrow can be recovered from just three digits and the index.
Its next row is a majority, since the carry out of three binary
inputs is one exactly when at least two inputs are one. -/
private def par (E : ℕ → ℕ → ℤ) (d n : ℕ) :=
  (E d n + E d (n+1) + E d (n+2) + ((n : ℤ)+2)/2^d)%2

private lemma parity_borrow (d n : ℕ) : par digit d n = borrow d n := by
  have a1 := columns d n
  have a2 := borrow_bits d n
  unfold mask modsize at a1
  unfold par
  omega

private lemma steady_digit (d : ℕ) (hd : 2 ≤ d) (t : ℕ) (h : (t : ℤ) < modsize d) :
    digit (d+d) t = -high (d+d) t := by
  unfold digit
  rcases double_high d hd t h with e|e <;> omega

private lemma steady_row (d : ℕ) (hd : 2 ≤ d) (t : ℕ) (h : t+2 < 2^d) :
    digit (d+d) t + digit (d+d) (t+2) =
      digit (d+d) (t+1) + par digit (d+d) t := by
  have bound : (t : ℤ)+2 < modsize d := by unfold modsize; exact_mod_cast h
  have le : modsize d ≤ modsize (d+d) :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : d ≤ d+d)
  rw [parity_borrow, steady_digit d hd t (by omega),
    steady_digit d hd (t+2) (by omega), steady_digit d hd (t+1) (by omega)]
  have e := high_short (d+d) t (by omega)
  omega

private lemma majority (d n : ℕ) :
    par digit (d+1) n = if 2 ≤ digit d n + digit d (n+2) + par digit d n then 1 else 0 := by
  rw [parity_borrow, parity_borrow]
  have g := columns d n
  have hb := borrow_bits d n
  have hb' := borrow_bits (d+1) n
  have e0 := digit_bits d n
  have e2 := digit_bits d (n+2)
  split <;> omega

private lemma par_zero (n : ℕ) : par digit 0 n = 0 := (parity_borrow 0 n).trans (borrow_zero n)

private lemma par_shift (d n : ℕ) : par digit d (n + 3 * 2^d) = par digit d n := by
  rw [parity_borrow, parity_borrow]
  exact borrow_period d n

/- Choose one successful finite tree wider than this particular
prefix. No assumption about the intervening scales is needed. -/
private lemma sparse (first : H1) (n : ℕ) : zeros n ≤ 12 := by
  obtain ⟨r, hr, h⟩ := first n
  have le : r < 4^r := Nat.lt_pow_self (by decide : 1 < 4)
  have hw : 3 ≤ 4^r := by
    have := Nat.pow_le_pow_right (n:=4) (by decide) (show 1 ≤ r by omega)
    omega
  refine (survives_zero r n (by omega)).trans ?_
  exact h digit phase (fun d _ t _ => digit_bits d t)
    (fun d _ => ⟨first_bit d, next_bit d⟩) (fun t _ => par_zero t)
    (fun d _ t _ => majority d t) (fun d _ t _ => par_shift d t)
    (fun d _ => ⟨phase_odd d, fun t _ =>
      ⟨by unfold phase; omega, fun _ => phase_three d t, fun _ => phase_toggle d t⟩⟩)
    (survivors (4^r)) (survivors_start _ hw) (fun d _ => survivors_next _ d)

private lemma row_index (j K : ℕ) (h : 2^(K+2) ≤ j) :
    ∃ d : ℕ, K ≤ d ∧ 2 ≤ d ∧ 2^d < 2*(6*j) ∧ 6*j ≤ 2^d := by
  have pos : 0 < j := lt_of_lt_of_le (by positivity) h
  have q : ∃ d : ℕ, 6*j ≤ 2^d := ⟨6*j, Nat.lt_two_pow_self.le⟩
  let d := Nat.find q
  have top : 6*j ≤ 2^d := Nat.find_spec q
  have hdk : K+2 < d := by
    by_contra! bad
    have v : 2^d ≤ (2:ℕ)^(K+2) := Nat.pow_le_pow_right (by decide) bad
    omega
  refine ⟨d, by omega, by omega, ?_, top⟩
  have m : ¬ 6*j ≤ 2^(d-1) := Nat.find_min q (show d-1 < d by omega)
  rw [show 2^d = (2:ℕ)^(d-1)*2 by rw [← pow_succ, show d-1+1 = d by omega]]
  omega

/- Between successive losses, the first gain has the smallest
preceding tally among the gains. Outside a gain, move forward
until a gain or the last complete block is reached. -/
private def first_gain (W : ℕ) (b : ℕ → ℤ) (j : ℕ) : Prop :=
  0 < gain b j ∧ ∀ k : ℕ, W < 2*(6*k) → k < j → 0 < gain b k →
    ∃ u, k < u ∧ u < j ∧ gain b u < 0

private lemma tally_mono (b : ℕ → ℤ) (k j : ℕ) (kj : k < j) (pk : 0 < gain b k)
    (h : ∀ u, k < u → u < j → 0 ≤ gain b u) :
    tally b k ≤ tally b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : tally b (j+1) = tally b j + gain b j := sum_range_succ _ _
    by_cases a : j = k
    · subst j
      omega
    have e1 := ih (by omega) (fun u hu hj => h u hu (by omega))
    have e2 := h j (by omega) (by omega)
    omega

private lemma check_first (W : ℕ) (b : ℕ → ℤ)
    (h : ∀ j : ℕ, W < 2*(6*j) → 6*j ≤ W →
      (W < 6*(j+1) ∨ first_gain W b j) → 8 ≤ tally b j)
    (j : ℕ) (l : W < 2*(6*j)) (r : 6*j ≤ W)
    (test : W < 6*(j+1) ∨ 0 < gain b j) : 8 ≤ tally b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases test with t|t
    · exact h j l r (Or.inl t)
    by_cases q : first_gain W b j
    · exact h j l r (Or.inr q)
    unfold first_gain at q
    rw [and_iff_right t] at q
    push Not at q
    obtain ⟨k, lk, kj, pk, a⟩ := q
    exact (ih k kj lk (by omega) (Or.inr pk)).trans (tally_mono b k j kj pk a)

private lemma tally_nonrise (b : ℕ → ℤ) (j : ℕ) (h : ¬ 0 < gain b j) :
    tally b (j+1) ≤ tally b j := by
  unfold tally
  rw [sum_range_succ]
  omega

private lemma before_gain (W : ℕ) (b : ℕ → ℤ)
    (h : ∀ j : ℕ, W < 2*(6*j) → 6*j ≤ W →
      (W < 6*(j+1) ∨ 0 < gain b j) →
      8 ≤ tally b j) (j : ℕ) (l : W < 2*(6*j)) (r : 6*j ≤ W) : 8 ≤ tally b j := by
  suffices aux : ∀ k j : ℕ, W < 2*(6*j) → 6*j ≤ W → W-6*j ≤ k → 8 ≤ tally b j from
    aux _ _ l r le_rfl
  intro k
  induction k with
  | zero =>
    intro s lo hi dist
    exact h s lo hi (Or.inl (by omega))
  | succ k ih =>
    intro s lo hi dist
    by_cases t : W < 6*(s+1)
    · exact h s lo hi (Or.inl t)
    by_cases u : 0 < gain b s
    · exact h s lo hi (Or.inr u)
    exact (ih (s+1) (by omega) (by omega) (by omega)).trans (tally_nonrise b s u)

private lemma high_mass (second : H2) : ∃ J, ∀ j ≥ J, (12:ℤ)+4 ≤ mass (6*j) := by
  obtain ⟨K, h⟩ := second
  refine ⟨2^(K+2), ?_⟩
  intro j hj
  obtain ⟨d, hk, hd, l, r⟩ := row_index j K hj
  have htable := h d hk digit (fun d _ t _ => digit_bits d t)
    (fun d _ => ⟨first_bit d, next_bit d⟩) (fun t _ => par_zero t)
    (fun d _ t _ => majority d t) (fun d _ t _ => par_shift d t) (row_shift _ _)
    (steady_row d hd)
  have z : 8 ≤ tally (par digit (d+d)) j :=
    before_gain (2^d) (par digit (d+d)) (check_first _ _ htable) j l r
  rw [show par digit (d+d) = borrow (d+d) by funext t; exact parity_borrow (d+d) t] at z
  rw [block_tally d hd j (by unfold modsize; exact_mod_cast r)]
  omega

/- The two estimates imply the stronger conclusion for all large
prefixes. Twice eight pays for up to twelve zeros and a displacement
of at most three, leaving a strict surplus. -/
theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture2_R2.H2 := by
  intro first second
  obtain ⟨J, h⟩ := high_mass second
  refine ⟨6*J, ?_⟩
  intro n hn _
  have m := interpolate h (n+6) (by omega)
  rw [mass_count] at m
  have z := sparse first (n+6)
  unfold excess at m
  omega

end OMA.R_OeisA182510_conjecture2_R2_H2_R1
