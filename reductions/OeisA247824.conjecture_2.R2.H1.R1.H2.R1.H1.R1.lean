import OMAReductions.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

-- Reduction OeisA247824.conjecture_2.R2.H1.R1.H2.R1.H1.R1 of step OeisA247824.conjecture_2.R2.H1.R1.H2.R1.H1
-- Credit: @ztian9959-cmd

/-!
Exact 3-way Legendre prime-splitting reduction of
`((Icc 2 81744924555067).filter fun n => n.Prime ∨ 43399 < n.minFac).card = 4327835360391`.

1. Proves `π(43399) = 4525` in-kernel via logarithmic `repeatMarks` bitmask sieve + 5-step SWAR
   popcount + `prefix_product` bignum prefix sum (reusing `H2PrefixProduct.prefix_product`).
2. Relates the target to `Φ(X, p ≤ 43399) + π(43399) - 1`.
3. Splits `Φ(X, p ≤ 43399)` at `y₀ = 3001` (431 primes, `3007⁴ > X`) and `M = 10000` (1229 primes):
   - `H1`: `Φ(X, p ≤ 3001) = 5715989265601` (only 431 primes)
   - `H2`: `∑_{3001 < p ≤ 10000} Φ(⌊X/p⌋, q < p) = 742174802669` (every argument `< p³`)
   - `H3`: `∑_{10000 < p ≤ 43399} Φ(⌊X/p⌋, q < p) = 645979107065` (every argument `≤ 8.17×10⁹ < p³`)
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1_H1_R1

open Finset

private def Phi (ps : List ℕ) (x : ℕ) : ℕ :=
  ((Icc 1 x).filter fun n => ∀ p ∈ ps, ¬ p ∣ n).card

private def repeatMarksAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
      if k = 0 then 0
      else
        let h := k / 2
        let lo := repeatMarksAux p fuel h
        let dbl := lo ||| (lo <<< (h * p))
        if k % 2 = 0 then dbl else dbl ||| (1 <<< ((k - 1) * p))

private def repeatMarks (p k : ℕ) : ℕ := repeatMarksAux p 32 k

private theorem repeatMarksAux_testBit (p : ℕ) (hp : 0 < p) :
    ∀ fuel k i : ℕ, k < 2 ^ fuel →
      (repeatMarksAux p fuel k).testBit i = decide (p ∣ i ∧ i < k * p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k i hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [repeatMarksAux, Nat.zero_testBit]
  | succ fuel ih =>
    intro k i hk
    cases k with
    | zero => simp [repeatMarksAux, Nat.zero_testBit]
    | succ k =>
      simp only [repeatMarksAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      set h := (k + 1) / 2
      have hh_lt : h < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hdbl : ((repeatMarksAux p fuel h ||| (repeatMarksAux p fuel h <<< (h * p))).testBit i) =
          decide (p ∣ i ∧ i < (2 * h) * p) := by
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih h i hh_lt, ih h (i - h * p) hh_lt]
        have h2hp : (2 * h) * p = h * p + h * p := by ring
        by_cases hge : h * p ≤ i
        · have hsub : p ∣ i - h * p ↔ p ∣ i := by
            constructor
            · intro hd
              have : i = (i - h * p) + h * p := by omega
              rw [this]; exact dvd_add hd (dvd_mul_left p h)
            · rintro ⟨c, rfl⟩
              exact ⟨c - h, by rw [Nat.mul_sub_left_distrib, mul_comm h p]⟩
          by_cases hdiv : p ∣ i <;> by_cases hlt : i < h * p + h * p <;>
            simp [hge, hsub, hdiv, h2hp, show ¬ i < h * p by omega,
              show i - h * p < h * p ↔ i < h * p + h * p by omega, hlt]
        · by_cases hdiv : p ∣ i <;>
            simp [hge, hdiv, h2hp, show i < h * p by omega, show i < h * p + h * p by omega]
      split_ifs with heven
      · rw [hdbl]
        have h2h : 2 * h = k + 1 := by omega
        rw [h2h]
      · rw [Nat.testBit_or, hdbl, Nat.testBit_shiftLeft]
        have h2h : 2 * h = k := by omega
        rw [h2h]
        have hkp : (k + 1) * p = k * p + p := by ring
        by_cases heq : i = k * p
        · subst heq
          simp [dvd_mul_left p k, hkp, hp]
        · have hbit : (decide (k * p ≤ i) && (1 : ℕ).testBit (i - k * p)) = false := by
            by_cases hge : k * p ≤ i
            · simp only [hge, decide_true, Bool.true_and]
              obtain ⟨m, hm⟩ : ∃ m, i - k * p = m + 1 := ⟨i - k * p - 1, by omega⟩
              rw [hm, Nat.testBit_succ]; simp
            · simp [hge]
          rw [hbit, Bool.or_false]
          by_cases hdiv : p ∣ i
          · obtain ⟨c, rfl⟩ := hdiv
            have hck : c ≠ k := fun hc => heq (by rw [hc, mul_comm])
            have hiff : p * c < k * p ↔ p * c < (k + 1) * p := by
              constructor
              · intro hlt; nlinarith
              · intro hlt
                have hcle : c < k + 1 := by nlinarith
                have hclt : c < k := by omega
                nlinarith
            simp [dvd_mul_right, hiff]
          · simp [hdiv]

private theorem repeatMarks_testBit (p : ℕ) (hp : 0 < p) (k i : ℕ) (hk : k < 2 ^ 32) :
    (repeatMarks p k).testBit i = decide (p ∣ i ∧ i < k * p) :=
  repeatMarksAux_testBit p hp 32 k i hk

/-- Initial mask for `[1, L]`: bits `1..L` are `1`, bit `0` and bits `> L` are `0`. -/
private def initMask (L : ℕ) : ℕ := ((1 <<< L) - 1) <<< 1

private theorem initMask_testBit (L i : ℕ) :
    (initMask L).testBit i = decide (1 ≤ i ∧ i ≤ L) := by
  unfold initMask
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : 1 ≤ i
  · by_cases hle : i ≤ L
    · simp [hi, hle, show i - 1 < L by omega]
    · simp [hi, hle, show ¬ i - 1 < L by omega]
  · simp [hi]

/-- Clear all multiples of `p` in `[0, L]` from `mask` via `mask ^^^ (mask &&& repeatMarks ...)`. -/
private def clearMultiples (L p mask : ℕ) : ℕ :=
  mask ^^^ (mask &&& repeatMarks p (L / p + 1))

private theorem clearMultiples_testBit (L p mask i : ℕ) (hp : 0 < p) (hL : L + 1 < 2 ^ 32) (hi : i ≤ L) :
    (clearMultiples L p mask).testBit i = (mask.testBit i && !decide (p ∣ i)) := by
  unfold clearMultiples
  rw [Nat.testBit_xor, Nat.testBit_and, repeatMarks_testBit p hp _ _ (by have := Nat.div_le_self L p; omega)]
  have hlt : i < (L / p + 1) * p := by
    have := Nat.lt_div_mul_add hp (a := L)
    nlinarith
  simp only [hlt, and_true]
  cases mask.testBit i <;> cases decide (p ∣ i) <;> rfl

/-- Sieve bitmask for `[1, L]` removing all multiples of primes in `ps`. -/
private def sieveMask (L : ℕ) : List ℕ → ℕ
  | [] => initMask L
  | p :: ps => clearMultiples L p (sieveMask L ps)

private theorem sieveMask_testBit (L : ℕ) (hL : L + 1 < 2 ^ 32) : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 < p) →
    ∀ i : ℕ, (sieveMask L ps).testBit i = decide (1 ≤ i ∧ i ≤ L ∧ ∀ p ∈ ps, ¬ p ∣ i)
  | [], _, i => by
      simp only [sieveMask, initMask_testBit, List.not_mem_nil, false_implies, implies_true, and_true]
  | p :: ps, hpos, i => by
      have hp : 0 < p := hpos p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
      by_cases hi : i ≤ L
      · simp only [sieveMask]
        rw [clearMultiples_testBit L p _ i hp hL hi, sieveMask_testBit L hL ps hps i]
        by_cases h1 : 1 ≤ i <;> by_cases hd : p ∣ i <;>
          by_cases hrest : ∀ q ∈ ps, ¬ q ∣ i <;>
          simp [h1, hi, hd, hrest]
      · have hzero_all : ∀ l, (sieveMask L l).testBit i = false := by
          intro l; induction l with
          | nil => simp [sieveMask, initMask_testBit, hi]
          | cons a as ih =>
            simp only [sieveMask, clearMultiples, Nat.testBit_xor, Nat.testBit_and, ih, Bool.false_and, Bool.xor_false]
        simp [hzero_all (p :: ps), hi]

/-! ### 3. H2PrefixProduct: Verify `K` block prefix sums in ONE GMP multiplication! -/

private def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * B ^ i
private def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B ^ i
private def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i + 1), f j

private theorem prefix_product (B n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B ^ n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    have hpack_head : ∀ (g : ℕ → ℕ), pack B g (n + 1) = g 0 + B * pack B (fun i => g (i + 1)) n := by
      intro g; unfold pack; rw [sum_range_succ', add_comm, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    have hpre_head : ∀ i, pre f (i + 1) = f 0 + pre (fun j => f (j + 1)) i := by
      intro i; unfold pre; rw [sum_range_succ']; exact add_comm _ _
    have hpack_pre : pack B (pre f) (n + 1) = f 0 * rep B (n + 1) + B * pack B (pre (fun j => f (j + 1))) n := by
      rw [hpack_head]; simp only [hpre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
      rw [sum_range_succ' (f := fun i => B ^ i)]
      simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]; ring
    rw [hpack_pre, hpack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i + 1))).mul_left' B
    rw [← pow_succ'] at h
    exact Nat.ModEq.trans (by
      have hrep : rep B (n + 1) = rep B n + B ^ n := by unfold rep; rw [sum_range_succ]
      rw [hrep, mul_add, mul_add]
      have hdvd : B ^ (n + 1) ∣ B * (pack B (fun i => f (i + 1)) n * B ^ n) :=
        ⟨pack B (fun i => f (i + 1)) n, by rw [pow_succ']; ring⟩
      simp [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]) h



/-! ## Block 4: Logarithmic SWAR Popcount + Bignum Prefix-Sum Bridge to `Phi` -/

/-- `pack (2^w) f m` bit characterization: for `w > 0` and all lanes `< 2^w`,
bit `i` is bit `i % w` of lane `i / w`. -/
private theorem pack_two_pow_testBit (w : ℕ) (hw : 0 < w) :
    ∀ (m : ℕ) (f : ℕ → ℕ), (∀ k < m, f k < 2 ^ w) →
      ∀ i : ℕ, (pack (2 ^ w) f m).testBit i =
        if i / w < m then (f (i / w)).testBit (i % w) else false := by
  intro m
  induction m with
  | zero =>
    intro f _ i
    simp [pack, Nat.zero_testBit]
  | succ m ih =>
    intro f hf i
    have hpack : pack (2 ^ w) f (m + 1) = f 0 + 2 ^ w * pack (2 ^ w) (fun k => f (k + 1)) m := by
      unfold pack
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, pow_succ', add_comm]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpack]
    have hf0 : f 0 < 2 ^ w := hf 0 (Nat.succ_pos m)
    have htb_add : ∀ (a b j : ℕ), a < 2 ^ w →
        (a + 2 ^ w * b).testBit j = if j < w then a.testBit j else b.testBit (j - w) := by
      intro a b j ha
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hj : j < w
      · have hpow : 2 ^ w = 2 ^ j * 2 ^ (w - j) := by rw [← pow_add]; congr 1; omega
        have hdiv : (a + 2 ^ w * b) / 2 ^ j = a / 2 ^ j + 2 ^ (w - j) * b := by
          rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
        have h2dvd : 2 ∣ 2 ^ (w - j) := dvd_pow_self 2 (by omega)
        have hmod : (a / 2 ^ j + 2 ^ (w - j) * b) % 2 = (a / 2 ^ j) % 2 := by
          obtain ⟨c, hc⟩ := h2dvd
          rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
        simp [hj, hdiv, hmod]
      · have hle : w ≤ j := by omega
        have hpow : 2 ^ j = 2 ^ w * 2 ^ (j - w) := by rw [← pow_add]; congr 1; omega
        have hdiv : (a + 2 ^ w * b) / 2 ^ j = b / 2 ^ (j - w) := by
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
              Nat.div_eq_of_lt ha, zero_add]
        simp [hj, hdiv]
    rw [htb_add _ _ i hf0]
    have ih' := ih (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
    by_cases hi : i < w
    · have hdiv0 : i / w = 0 := Nat.div_eq_of_lt hi
      have hmod : i % w = i := Nat.mod_eq_of_lt hi
      simp [hi, hdiv0, hmod]
    · have hle : w ≤ i := by omega
      have hdiv : i / w = (i - w) / w + 1 := by
        have := Nat.div_eq_sub_div hw hle; omega
      have hmod : i % w = (i - w) % w := Nat.mod_eq_sub_mod hle
      rw [if_neg hi, ih' (i - w), hdiv, hmod]
      by_cases hlt : (i - w) / w < m <;> simp [hlt]

/-- `repeatMarks w n` equals `rep (2^w) n = pack (2^w) (fun _ => 1) n`!
This gives an `O(log n)` GMP computation of `rep (2^w) n`. -/
private theorem repeatMarks_eq_rep (w n : ℕ) (hw : 0 < w) (hn : n < 2 ^ 32) :
    repeatMarks w n = rep (2 ^ w) n := by
  have hrep : rep (2 ^ w) n = pack (2 ^ w) (fun _ => 1) n := by
    unfold rep pack; simp
  rw [hrep]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [repeatMarks_testBit w hw n i hn, pack_two_pow_testBit w hw n (fun _ => 1)
    (fun _ _ => Nat.one_lt_two_pow (by omega)) i]
  by_cases hlt : i / w < n
  · have hilt : i < n * w := by
      have h1 := Nat.div_add_mod i w
      have h2 := Nat.mod_lt i hw
      nlinarith
    by_cases hmod : i % w = 0
    · have hdvd : w ∣ i := Nat.dvd_of_mod_eq_zero hmod
      simp [hlt, hilt, hmod, hdvd]
    · have hndvd : ¬ w ∣ i := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
      obtain ⟨m, hm⟩ : ∃ m, i % w = m + 1 := ⟨i % w - 1, by omega⟩
      simp [hlt, hilt, hndvd, hm, Nat.testBit_succ]
  · have hge : ¬ i < n * w := by
      have hge_div : n ≤ i / w := by omega
      have h1 := Nat.div_add_mod i w
      have h2 : n * w ≤ i / w * w := Nat.mul_le_mul_right w hge_div
      rw [mul_comm] at h1
      omega
    simp [hlt, hge]

/-- `pack` of a `2^w`-packed number is strictly less than `(2^w)^m`. -/
private theorem pack_lt_pow (B : ℕ) :
    ∀ (m : ℕ) (f : ℕ → ℕ), (∀ k < m, f k < B) → pack B f m < B ^ m := by
  intro m
  induction m with
  | zero => intro f _; simp [pack]
  | succ m ih =>
    intro f hf
    unfold pack
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : pack B f m < B ^ m := ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 : f m < B := hf m (Nat.lt_succ_self m)
    unfold pack at h1
    have h2' : (f m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ h2
    linarith

/-- Extract lane `j` from `pack (2^w) f m` via bitshift and mask. -/
private theorem pack_two_pow_lane (w m j : ℕ) (hw : 0 < w) (f : ℕ → ℕ)
    (hf : ∀ k < m, f k < 2 ^ w) (hj : j < m) :
    (pack (2 ^ w) f m >>> (j * w)) &&& ((1 <<< w) - 1) = f j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
      pack_two_pow_testBit w hw m f hf (j * w + t)]
  by_cases ht : t < w
  · have hdiv : (j * w + t) / w = j := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left w j), Nat.mul_div_cancel j hw,
          Nat.div_eq_of_lt ht, add_zero]
    have hmod : (j * w + t) % w = t := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
    simp [ht, hdiv, hmod, hj]
  · have hfj : (f j).testBit t = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf j hj) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ht, hfj]

/-- Even-lane bitmask: `w` ones in every even `w`-bit lane `0, 2, ..., 2(n-1)`. -/
private def evenMask (w n : ℕ) : ℕ :=
  ((1 <<< w) - 1) * repeatMarks (2 * w) n

private theorem evenMask_eq_pack (w n : ℕ) (hw : 0 < w) (hn : n < 2 ^ 32) :
    evenMask w n = pack (2 ^ (2 * w)) (fun _ => 2 ^ w - 1) n := by
  unfold evenMask
  rw [repeatMarks_eq_rep (2 * w) n (by omega) hn, Nat.shiftLeft_eq, one_mul]
  unfold rep pack
  rw [Finset.mul_sum]

/-- One SWAR lane-doubling step: adds adjacent `w`-bit lanes in parallel! -/
private def swarStep (w n A : ℕ) : ℕ :=
  let m := evenMask w n
  (A &&& m) + ((A >>> w) &&& m)

private theorem swarStep_eq (w n : ℕ) (hw : 0 < w) (hn : n < 2 ^ 32) (f : ℕ → ℕ)
    (hf : ∀ k < 2 * n, f k < 2 ^ w) :
    swarStep w n (pack (2 ^ w) f (2 * n)) =
      pack (2 ^ (2 * w)) (fun j => f (2 * j) + f (2 * j + 1)) n := by
  unfold swarStep
  have h2w : 0 < 2 * w := by omega
  have hlt_mask : ∀ k < n, 2 ^ w - 1 < 2 ^ (2 * w) := by
    intro _ _
    have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  have hlt_even : ∀ j < n, f (2 * j) < 2 ^ (2 * w) := fun j hj =>
    lt_of_lt_of_le (hf (2 * j) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt_odd : ∀ j < n, f (2 * j + 1) < 2 ^ (2 * w) := fun j hj =>
    lt_of_lt_of_le (hf (2 * j + 1) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hlo : pack (2 ^ w) f (2 * n) &&& evenMask w n =
      pack (2 ^ (2 * w)) (fun j => f (2 * j)) n := by
    rw [evenMask_eq_pack w n hw hn]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,
        pack_two_pow_testBit w hw (2 * n) f hf i,
        pack_two_pow_testBit (2 * w) h2w n (fun _ => 2 ^ w - 1) hlt_mask i,
        pack_two_pow_testBit (2 * w) h2w n (fun j => f (2 * j)) hlt_even i]
    by_cases hq : i / (2 * w) < n
    · have hr : i % (2 * w) < 2 * w := Nat.mod_lt i h2w
      by_cases hlow : i % (2 * w) < w
      · have hdiv_w : i / w = 2 * (i / (2 * w)) := by
          have h1 : i = (2 * w) * (i / (2 * w)) + i % (2 * w) := (Nat.div_add_mod i (2 * w)).symm
          have h2 : i = w * (2 * (i / (2 * w))) + i % (2 * w) := by linarith
          conv_lhs => rw [h2]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hlow, add_zero]
        have hmod_w : i % w = i % (2 * w) := by
          have h1 : i = w * (2 * (i / (2 * w))) + i % (2 * w) := by
            have := (Nat.div_add_mod i (2 * w)).symm; linarith
          conv_lhs => rw [h1]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
        simp [hq, hdiv_w, hmod_w, Nat.testBit_two_pow_sub_one, hlow, show 2 * (i / (2 * w)) < 2 * n by omega]
      · have hge : w ≤ i % (2 * w) := by omega
        have hfj : (f (2 * (i / (2 * w)))).testBit (i % (2 * w)) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf (2 * (i / (2 * w))) (by omega))
            (Nat.pow_le_pow_right (by decide) hge))
        simp [hq, Nat.testBit_two_pow_sub_one, hlow, hfj]
    · simp [hq]
  have hhi : (pack (2 ^ w) f (2 * n) >>> w) &&& evenMask w n =
      pack (2 ^ (2 * w)) (fun j => f (2 * j + 1)) n := by
    rw [evenMask_eq_pack w n hw hn]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight,
        pack_two_pow_testBit w hw (2 * n) f hf (w + i),
        pack_two_pow_testBit (2 * w) h2w n (fun _ => 2 ^ w - 1) hlt_mask i,
        pack_two_pow_testBit (2 * w) h2w n (fun j => f (2 * j + 1)) hlt_odd i]
    by_cases hq : i / (2 * w) < n
    · by_cases hlow : i % (2 * w) < w
      · have hdiv_w : (w + i) / w = 2 * (i / (2 * w)) + 1 := by
          have h1 : i = (2 * w) * (i / (2 * w)) + i % (2 * w) := (Nat.div_add_mod i (2 * w)).symm
          have h2 : w + i = w * (2 * (i / (2 * w)) + 1) + i % (2 * w) := by linarith
          conv_lhs => rw [h2]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hlow, add_zero]
        have hmod_w : (w + i) % w = i % (2 * w) := by
          have h1 : w + i = w * (2 * (i / (2 * w)) + 1) + i % (2 * w) := by
            have := (Nat.div_add_mod i (2 * w)).symm; linarith
          conv_lhs => rw [h1]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
        simp [hq, hdiv_w, hmod_w, Nat.testBit_two_pow_sub_one, hlow, show 2 * (i / (2 * w)) + 1 < 2 * n by omega]
      · have hge : w ≤ i % (2 * w) := by omega
        have hfj : (f (2 * (i / (2 * w)) + 1)).testBit (i % (2 * w)) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf (2 * (i / (2 * w)) + 1) (by omega))
            (Nat.pow_le_pow_right (by decide) hge))
        simp [hq, Nat.testBit_two_pow_sub_one, hlow, hfj]
    · simp [hq]
  dsimp only; rw [hlo, hhi]
  unfold pack
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring


/-- Any `M < 2 ^ m` equals `pack 2 (fun i => (M.testBit i).toNat) m`. -/
private theorem nat_eq_pack_two (m M : ℕ) (hM : M < 2 ^ m) :
    M = pack (2 ^ 1) (fun i => (M.testBit i).toNat) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_two_pow_testBit 1 (by decide) m (fun i => (M.testBit i).toNat)
    (fun k _ => by cases M.testBit k <;> decide) i]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hi : i < m
  · cases M.testBit i <;> simp [hi]
  · have hfalse : M.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hfalse]

/-- 5-step SWAR popcount over `n` 32-bit blocks of `M` (parallel in GMP!). -/
private def swarPop32 (n M : ℕ) : ℕ :=
  let m1 := swarStep 1 (16 * n) M
  let m2 := swarStep 2 (8 * n) m1
  let m3 := swarStep 4 (4 * n) m2
  let m4 := swarStep 8 (2 * n) m3
  swarStep 16 n m4

/-- Popcount of the `j`-th 32-bit block of `M`. -/
private def blockPop32 (M j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range 32, (M.testBit (32 * j + t)).toNat

/-- Single reusable SWAR doubling lemma for block popcounts (eliminates repetition!). -/
private lemma swarStep_block (w n : ℕ) (hw : 0 < w) (hw_lt : w < 2 ^ w) (hn : n < 2 ^ 32) (M : ℕ) :
    swarStep w n (pack (2 ^ w) (fun j => ∑ t ∈ Finset.range w, (M.testBit (w * j + t)).toNat) (2 * n)) =
      pack (2 ^ (2 * w)) (fun j => ∑ t ∈ Finset.range (2 * w), (M.testBit ((2 * w) * j + t)).toNat) n := by
  have hle : ∀ k < 2 * n, ∑ t ∈ Finset.range w, (M.testBit (w * k + t)).toNat < 2 ^ w := by
    intro k _
    have hsum : ∑ t ∈ Finset.range w, (M.testBit (w * k + t)).toNat ≤ w := by
      calc ∑ t ∈ Finset.range w, (M.testBit (w * k + t)).toNat
          ≤ ∑ _t ∈ Finset.range w, 1 := Finset.sum_le_sum fun _ _ => by cases M.testBit _ <;> decide
        _ = w := by simp
    omega
  rw [swarStep_eq w n hw hn _ hle]
  unfold pack
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  dsimp only
  rw [two_mul w, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    congr 2; ring
  · refine Finset.sum_congr rfl fun t _ => ?_
    congr 2; ring

private theorem swarPop32_eq (n M : ℕ) (hn : 16 * n < 2 ^ 32) (hM : M < 2 ^ (32 * n)) :
    swarPop32 n M = pack (2 ^ 32) (blockPop32 M) n := by
  unfold swarPop32
  dsimp only
  have h0 : M = pack (2 ^ 1) (fun j => ∑ t ∈ Finset.range 1, (M.testBit (1 * j + t)).toNat) (2 * (16 * n)) := by
    conv_lhs => rw [nat_eq_pack_two (2 * (16 * n)) M (by rwa [show 2 * (16 * n) = 32 * n by ring])]
    unfold pack; refine Finset.sum_congr rfl fun j _ => by simp
  conv_lhs => rw [h0]
  rw [swarStep_block 1 (16 * n) (by decide) (by decide) hn M, show 2 * 1 = 2 from rfl]
  rw [show (16 * n : ℕ) = 2 * (8 * n) by ring]
  rw [swarStep_block 2 (8 * n) (by decide) (by decide) (by omega) M, show 2 * 2 = 4 from rfl]
  rw [show (8 * n : ℕ) = 2 * (4 * n) by ring]
  rw [swarStep_block 4 (4 * n) (by decide) (by decide) (by omega) M, show 2 * 4 = 8 from rfl]
  rw [show (4 * n : ℕ) = 2 * (2 * n) by ring]
  rw [swarStep_block 8 (2 * n) (by decide) (by decide) (by omega) M, show 2 * 8 = 16 from rfl]
  rw [swarStep_block 16 n (by decide) (by decide) (by omega) M, show 2 * 16 = 32 from rfl]
  rfl

/-- Bignum prefix-sum table of 32-bit block popcounts via ONE GMP multiplication! -/
private def prefixTable32 (n M : ℕ) : ℕ :=
  (swarPop32 n M * repeatMarks 32 n) &&& ((1 <<< (32 * n)) - 1)

private theorem pre_blockPop32_eq (M j : ℕ) :
    pre (blockPop32 M) j = ∑ t ∈ Finset.range (32 * (j + 1)), (M.testBit t).toNat := by
  induction j with
  | zero => simp [pre, blockPop32]
  | succ j ih =>
    unfold pre at ih ⊢
    rw [Finset.sum_range_succ, ih, show 32 * (j + 1 + 1) = 32 * (j + 1) + 32 by ring,
        Finset.sum_range_add]
    rfl

private theorem prefixTable32_eq (n M : ℕ) (hM : M < 2 ^ (32 * n)) (hn : 32 * n < 2 ^ 32) :
    prefixTable32 n M = pack (2 ^ 32) (pre (blockPop32 M)) n := by
  unfold prefixTable32
  rw [swarPop32_eq n M (by omega) hM, repeatMarks_eq_rep 32 n (by decide) (by omega),
      Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ (32 * n) = (2 ^ 32) ^ n by rw [← pow_mul]]
  have hmod := prefix_product (2 ^ 32) n (blockPop32 M)
  rw [Nat.ModEq] at hmod
  rw [hmod]
  apply Nat.mod_eq_of_lt
  apply pack_lt_pow
  intro k hk
  rw [pre_blockPop32_eq]
  calc ∑ t ∈ Finset.range (32 * (k + 1)), (M.testBit t).toNat
      ≤ ∑ _t ∈ Finset.range (32 * (k + 1)), 1 := Finset.sum_le_sum fun _ _ => by cases M.testBit _ <;> decide
    _ = 32 * (k + 1) := by simp
    _ ≤ 32 * n := Nat.mul_le_mul_left 32 hk
    _ < 2 ^ 32 := hn

/-- O(1) popcount of a single 32-bit word via constant-mask SWAR (ZERO repeatMarks calls!). -/
private def popcount32 (x : ℕ) : ℕ :=
  let x1 := (x &&& 0x55555555) + ((x >>> 1) &&& 0x55555555)
  let x2 := (x1 &&& 0x33333333) + ((x1 >>> 2) &&& 0x33333333)
  let x3 := (x2 &&& 0x0F0F0F0F) + ((x2 >>> 4) &&& 0x0F0F0F0F)
  let x4 := (x3 &&& 0x00FF00FF) + ((x3 >>> 8) &&& 0x00FF00FF)
  (x4 &&& 0x0000FFFF) + ((x4 >>> 16) &&& 0x0000FFFF)

private theorem popcount32_eq_swar (x : ℕ) : popcount32 x = swarPop32 1 x := by
  unfold popcount32 swarPop32 swarStep
  have h1 : evenMask 1 (16 * 1) = 0x55555555 := by decide
  have h2 : evenMask 2 (8 * 1) = 0x33333333 := by decide
  have h3 : evenMask 4 (4 * 1) = 0x0F0F0F0F := by decide
  have h4 : evenMask 8 (2 * 1) = 0x00FF00FF := by decide
  have h5 : evenMask 16 1 = 0x0000FFFF := by decide
  simp only [h1, h2, h3, h4, h5]

private theorem popcount32_eq (x : ℕ) (hx : x < 2 ^ 32) :
    popcount32 x = ∑ t ∈ Finset.range 32, (x.testBit t).toNat := by
  rw [popcount32_eq_swar, swarPop32_eq 1 x (by decide) (by simpa using hx)]
  simp [pack, blockPop32]

/-- O(1) prefix-popcount query on `(M, prefixTable32 n M)` for any `v < 32 * n`. -/
private def queryPrefix32 (M P v : ℕ) : ℕ :=
  let j := v / 32
  let r := v % 32
  let full := if j = 0 then 0 else (P >>> (32 * (j - 1))) &&& ((1 <<< 32) - 1)
  let word := (M >>> (32 * j)) &&& ((1 <<< (r + 1)) - 1)
  full + popcount32 word

private theorem queryPrefix32_eq (n M v : ℕ) (hM : M < 2 ^ (32 * n)) (hn : 32 * n < 2 ^ 32)
    (hv : v < 32 * n) :
    queryPrefix32 M (prefixTable32 n M) v = ∑ t ∈ Finset.range (v + 1), (M.testBit t).toNat := by
  unfold queryPrefix32
  dsimp only
  set j := v / 32
  set r := v % 32
  have hj_lt : j < n := by
    have := Nat.div_add_mod v 32; have := Nat.mod_lt v (by decide : 0 < 32); omega
  have hr_lt : r < 32 := Nat.mod_lt v (by decide)
  have hfull : (if j = 0 then 0 else (prefixTable32 n M >>> (32 * (j - 1))) &&& ((1 <<< 32) - 1)) =
      ∑ t ∈ Finset.range (32 * j), (M.testBit t).toNat := by
    split_ifs with hj0
    · simp [hj0]
    · rw [prefixTable32_eq n M hM hn, mul_comm 32 (j - 1)]
      rw [pack_two_pow_lane 32 n (j - 1) (by decide) (pre (blockPop32 M))
        (fun k hk => by
          rw [pre_blockPop32_eq]
          calc ∑ t ∈ Finset.range (32 * (k + 1)), (M.testBit t).toNat
              ≤ ∑ _t ∈ Finset.range (32 * (k + 1)), 1 := Finset.sum_le_sum fun _ _ => by cases M.testBit _ <;> decide
            _ = 32 * (k + 1) := by simp
            _ ≤ 32 * n := Nat.mul_le_mul_left 32 hk
            _ < 2 ^ 32 := hn)
        (by omega)]
      rw [pre_blockPop32_eq, show j - 1 + 1 = j by omega]
  have hword_lt : ((M >>> (32 * j)) &&& ((1 <<< (r + 1)) - 1)) < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos (r + 1)))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have htail : popcount32 ((M >>> (32 * j)) &&& ((1 <<< (r + 1)) - 1)) =
      ∑ t ∈ Finset.range (r + 1), (M.testBit (32 * j + t)).toNat := by
    rw [popcount32_eq _ hword_lt]
    have hrange32 : Finset.range 32 = Finset.range ((r + 1) + (32 - (r + 1))) := by congr 1; omega
    rw [hrange32, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range (32 - (r + 1)),
        (((M >>> (32 * j)) &&& ((1 <<< (r + 1)) - 1)).testBit (r + 1 + x)).toNat = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      have : ¬ (r + 1 + x < r + 1) := by omega
      simp [this]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
        Nat.testBit_shiftRight]
    simp [ht]
  rw [hfull, htail]
  have hv_eq : v + 1 = 32 * j + (r + 1) := by have := Nat.div_add_mod v 32; omega
  rw [hv_eq, ← Finset.sum_range_add]

private lemma lt_two_pow_of_testBit_false (M k : ℕ) (h : ∀ i ≥ k, M.testBit i = false) :
    M < 2 ^ k := by
  by_contra hge
  push Not at hge
  have hne : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos k) hge)
  have hlog : k ≤ M.log2 := (Nat.le_log2 hne).mpr hge
  have htrue : M.testBit M.log2 = true := Nat.testBit_log2 hne
  have hfalse : M.testBit M.log2 = false := h M.log2 hlog
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Final Bridge Theorem: `queryPrefix32` on `sieveMask L ps` computes `Phi ps v` EXACTLY! -/
private theorem queryPrefix32_sieveMask_eq_Phi (L n : ℕ) (ps : List ℕ)
    (hps : ∀ p ∈ ps, 0 < p) (hL : L < 32 * n) (hn : 32 * n < 2 ^ 32)
    (v : ℕ) (hv : v ≤ L) :
    queryPrefix32 (sieveMask L ps) (prefixTable32 n (sieveMask L ps)) v = Phi ps v := by
  have hM_lt : sieveMask L ps < 2 ^ (32 * n) := by
    apply lt_two_pow_of_testBit_false
    intro i hi
    rw [sieveMask_testBit L (by omega) ps hps i]
    have : ¬ (i ≤ L) := by omega
    simp [this]
  rw [queryPrefix32_eq n (sieveMask L ps) v hM_lt hn (by omega)]
  unfold Phi
  rw [Finset.card_eq_sum_ones]
  have hrange : Finset.Icc 1 v = (Finset.range (v + 1)).filter (fun i => 1 ≤ i) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [hrange, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [sieveMask_testBit L (by omega) ps hps i]
  have hiL : i ≤ L := by omega
  by_cases h1 : 1 ≤ i
  · by_cases hnd : ∀ p ∈ ps, ¬ p ∣ i
    · simp only [h1, hiL, true_and, decide_eq_true hnd, Bool.toNat_true, if_pos hnd]
    · simp only [h1, hiL, true_and, decide_eq_false hnd, Bool.toNat_false, if_neg hnd]
  · simp [h1]


/-! ### 1. Certified `π(43399) = 4525` via `sieveMask` + SWAR + `prefixTable32` -/

private def ps199 : List ℕ :=
  [199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && [2, 3, 5, 7, 11, 13].all fun d => decide (p < d * d ∨ p % d ≠ 0)

private lemma smallPrime_iff (p : ℕ) (hp : p < 225) : smallPrime p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    by_contra hnotp
    have hmf_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnotp
    have hmf_le : p.minFac ≤ 14 := by nlinarith
    have hmf_pr : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmem : p.minFac ∈ [2, 3, 5, 7, 11, 13] := by
      interval_cases hmf : p.minFac <;> simp_all <;> norm_num at hmf_pr
    have hchk := h.2 p.minFac hmem
    have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    rcases hchk with hlt | hne
    · nlinarith
    · exact hne hdvd
  · intro hpr
    simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hpr.two_le, fun d hd => ?_⟩
    by_cases hlt : p < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd_ge : 2 ≤ d := by simp at hd; omega
      have hd_lt : d < p := by nlinarith
      rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma mem_ps199_iff (p : ℕ) : p ∈ ps199 ↔ p ≤ 199 ∧ p.Prime := by
  constructor
  · intro hp
    have h1 : ps199.all (fun q => decide (q ≤ 199) && smallPrime q) = true := by decide
    have h := List.all_eq_true.mp h1 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, (smallPrime_iff p (by omega)).mp h.2⟩
  · rintro ⟨hle, hpr⟩
    have hall : (List.range 200).all (fun q => !smallPrime q || decide (q ∈ ps199)) = true := by
      decide
    have hmem : p ∈ List.range 200 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp hall p hmem
    have hsp : smallPrime p = true := (smallPrime_iff p (by omega)).mpr hpr
    simp [hsp] at h
    exact h

private lemma phi_43399_199 : Phi ps199 43399 = 4480 := by
  have hps : ∀ p ∈ ps199, 0 < p := by
    intro p hp; exact ((mem_ps199_iff p).mp hp).2.pos
  have h := queryPrefix32_sieveMask_eq_Phi 43399 1357 ps199 hps (by decide) (by decide) 43399 le_rfl
  have heval : queryPrefix32 (sieveMask 43399 ps199)
      (prefixTable32 1357 (sieveMask 43399 ps199)) 43399 = 4480 := rfl
  rw [heval] at h; exact h.symm

private lemma pi_199 : (Nat.primesLE 199).card = 46 := by
  have heq : Nat.primesLE 199 = ps199.toFinset := by
    ext p; simp [Nat.mem_primesLE, mem_ps199_iff]
  rw [heq]
  have hnd : ps199.Nodup := by decide
  rw [List.toFinset_card_of_nodup hnd]
  decide

private lemma pi_of_phi {N K : ℕ} (hN1 : 199 ≤ N) (hN2 : N < 209 ^ 2)
    (hphi : Phi ps199 N = K) : (Nat.primesLE N).card = K + 45 := by
  unfold Phi at hphi
  let R := (Icc 1 N).filter fun n => ∀ p ∈ ps199, ¬ p ∣ n
  have hR_eq : R = insert 1 ((Nat.primesLE N).filter (199 < ·)) := by
    ext n
    simp only [R, mem_filter, mem_Icc, mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, hle⟩, hnd⟩
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · right
        have hgt : 199 < n := by
          by_contra hle199
          have hm : n.minFac ∈ ps199 :=
            (mem_ps199_iff n.minFac).mpr ⟨le_trans (Nat.minFac_le (by omega)) (by omega),
              Nat.minFac_prime hn1⟩
          exact hnd n.minFac hm (Nat.minFac_dvd n)
        have hpr : n.Prime := by
          by_contra hnotp
          have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
          have hmf_le : n.minFac ≤ 208 := by nlinarith
          have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn1
          have hmf_le199 : n.minFac ≤ 199 := by
            by_contra hgt199
            have hmem : n.minFac ∈ List.range' 200 9 := by
              rw [List.mem_range']; exact ⟨n.minFac - 200, by omega, by omega⟩
            have hnone : (List.range' 200 9).all (fun q => !smallPrime q) = true := by decide
            have := List.all_eq_true.mp hnone n.minFac hmem
            have hsp : smallPrime n.minFac = true := (smallPrime_iff n.minFac (by omega)).mpr hmf_pr
            simp [hsp] at this
          exact hnd n.minFac ((mem_ps199_iff _).mpr ⟨hmf_le199, hmf_pr⟩) (Nat.minFac_dvd n)
        exact ⟨⟨hle, hpr⟩, hgt⟩
    · rintro (rfl | ⟨⟨hle, hpr⟩, hgt⟩)
      · exact ⟨⟨le_rfl, by omega⟩, fun p hp => ((mem_ps199_iff p).mp hp).2.not_dvd_one⟩
      · refine ⟨⟨hpr.one_le, hle⟩, fun p hp hdvd => ?_⟩
        obtain ⟨hp199, hppr⟩ := (mem_ps199_iff p).mp hp
        have := (Nat.prime_dvd_prime_iff_eq hppr hpr).mp hdvd
        omega
  have h1_not : 1 ∉ (Nat.primesLE N).filter (199 < ·) := by
    simp [Nat.mem_primesLE]
  have hcardR : R.card = 1 + ((Nat.primesLE N).filter (199 < ·)).card := by
    rw [hR_eq, card_insert_of_notMem h1_not, add_comm]
  have hpart := card_filter_add_card_filter_not (s := Nat.primesLE N) (p := (199 < ·))
  have hlow : (Nat.primesLE N).filter (fun n => ¬ 199 < n) = Nat.primesLE 199 := by
    ext n; simp only [mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hp⟩, hlt⟩ => ⟨by omega, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨by omega, hp⟩, by omega⟩⟩
  rw [hlow, pi_199] at hpart
  change R.card = K at hphi
  omega

private lemma pi_43399 : (Nat.primesLE 43399).card = 4525 :=
  pi_of_phi (N := 43399) (K := 4480) (by decide) (by decide) phi_43399_199

/-! ### 2. Exact Legendre Identity Relating Target to 3-Way Prime Split -/

open scoped Classical

private lemma kept_eq_phi_add_pi {x t : ℕ} (ht : 1 ≤ t) (htx : t ≤ x) :
    ((Icc 2 x).filter fun n => n.Prime ∨ t < n.minFac).card + 1 =
      ((Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE t, ¬ p ∣ n).card + (Nat.primesLE t).card := by
  let K := (Icc 2 x).filter fun n => n.Prime ∨ t < n.minFac
  let R := (Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE t, ¬ p ∣ n
  have hdisj : Disjoint (Nat.primesLE t) (R.erase 1) := by
    rw [disjoint_left]
    intro p hp hR
    rw [mem_erase, mem_filter] at hR
    exact hR.2.2 p hp (dvd_refl p)
  have hunion : K = Nat.primesLE t ∪ R.erase 1 := by
    ext n
    simp only [K, R, mem_union, mem_erase, mem_filter, mem_Icc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h2, hnx⟩, hpr | hmf⟩
      · by_cases hnt : n ≤ t
        · exact Or.inl ⟨hnt, hpr⟩
        · refine Or.inr ⟨by omega, ⟨by omega, hnx⟩, fun p ⟨hpt, hp⟩ hdvd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hdvd
          omega
      · refine Or.inr ⟨by omega, ⟨by omega, hnx⟩, fun p ⟨hpt, hp⟩ hdvd => ?_⟩
        have := Nat.minFac_le_of_dvd hp.two_le hdvd
        omega
    · rintro (⟨hnt, hpr⟩ | ⟨hn1, ⟨h1, hnx⟩, hnd⟩)
      · exact ⟨⟨hpr.two_le, hnt.trans htx⟩, Or.inl hpr⟩
      · refine ⟨⟨by omega, hnx⟩, Or.inr ?_⟩
        by_contra hle
        exact hnd n.minFac ⟨by omega, Nat.minFac_prime hn1⟩ (Nat.minFac_dvd n)
  have h1R : 1 ∈ R := by
    simp only [R, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, ht.trans htx⟩, fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one⟩
  have hK : K.card = (Nat.primesLE t).card + (R.erase 1).card := by
    rw [hunion, card_union_of_disjoint hdisj]
  have hR1 : (R.erase 1).card + 1 = R.card := card_erase_add_one h1R
  change K.card + 1 = R.card + (Nat.primesLE t).card
  omega

private lemma phi_split_primes {x y t : ℕ} (hyt : y ≤ t) :
    ((Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n).card =
      ((Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE t, ¬ p ∣ n).card +
      ∑ p ∈ (Nat.primesLE t).filter (y < ·),
        ((Icc 1 (x / p)).filter fun m => ∀ q ∈ Nat.primesLE (p - 1), ¬ q ∣ m).card := by
  let Ry := (Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n
  let Rt := (Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE t, ¬ p ∣ n
  let D := Ry.filter fun n => ∃ p ∈ Nat.primesLE t, p ∣ n
  let P := (Nat.primesLE t).filter (y < ·)
  let Q (p : ℕ) := (Icc 1 (x / p)).filter fun m => ∀ q ∈ Nat.primesLE (p - 1), ¬ q ∣ m
  have hpart := card_filter_add_card_filter_not (s := Ry) (p := fun n => ∃ p ∈ Nat.primesLE t, p ∣ n)
  have hnot : Ry.filter (fun n => ¬ ∃ p ∈ Nat.primesLE t, p ∣ n) = Rt := by
    ext n
    simp only [Ry, Rt, mem_filter, mem_Icc, not_exists, not_and, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1x, _⟩, hall⟩; exact ⟨h1x, hall⟩
    · rintro ⟨h1x, hall⟩; exact ⟨⟨h1x, fun p ⟨hpy, hp⟩ => hall p ⟨hpy.trans hyt, hp⟩⟩, hall⟩
  have hbij : (P.sigma Q).card = D.card := by
    refine card_bij (fun a _ => a.1 * a.2) ?_ ?_ ?_
    · rintro ⟨p, m⟩ h
      simp only [P, Q, mem_sigma, mem_filter, mem_Icc, Nat.mem_primesLE] at h
      obtain ⟨⟨⟨hpt, hp⟩, hyp⟩, ⟨⟨hm1, hmx⟩, hrough⟩⟩ := h
      have hpm_le : p * m ≤ x := by
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmx
      have hpm_pos : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (by have := hp.pos; positivity)
      simp only [D, Ry, mem_filter, mem_Icc, Nat.mem_primesLE]
      refine ⟨⟨⟨hpm_pos, hpm_le⟩, fun q ⟨hqy, hq⟩ hdvd => ?_⟩, p, ⟨hpt, hp⟩, dvd_mul_right p m⟩
      rcases hq.dvd_mul.mp hdvd with hqp | hqm
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp; omega
      · exact hrough q ⟨by omega, hq⟩ hqm
    · rintro ⟨p, m⟩ ha ⟨r, k⟩ hb heq
      simp only [P, Q, mem_sigma, mem_filter, mem_Icc, Nat.mem_primesLE] at ha hb
      change p * m = r * k at heq
      have hmin : ∀ (p m : ℕ), p.Prime → 1 ≤ m →
          (∀ q, q ≤ p - 1 ∧ q.Prime → ¬ q ∣ m) → (p * m).minFac = p := by
        intro p m hp hm hrough
        apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
        have hpm1 : p * m ≠ 1 := by have := hp.two_le; nlinarith
        have hmf_pr := Nat.minFac_prime hpm1
        rcases hmf_pr.dvd_mul.mp (Nat.minFac_dvd (p * m)) with h1 | h2
        · exact ((Nat.prime_dvd_prime_iff_eq hmf_pr hp).mp h1).symm.le
        · by_contra hlt
          exact hrough (p * m).minFac ⟨by omega, hmf_pr⟩ h2
      have h1 := hmin p m ha.1.1.2 ha.2.1.1 ha.2.2
      have h2 := hmin r k hb.1.1.2 hb.2.1.1 hb.2.2
      have hpr : p = r := h1.symm.trans ((congrArg Nat.minFac heq).trans h2)
      subst hpr
      have hmk : m = k := Nat.eq_of_mul_eq_mul_left ha.1.1.2.pos heq
      subst hmk; rfl
    · intro n hn
      simp only [D, Ry, mem_filter, mem_Icc, Nat.mem_primesLE] at hn
      obtain ⟨⟨⟨hn1, hnx⟩, hny⟩, r, ⟨hrt, hr⟩, hrn⟩ := hn
      have hn_ne1 : n ≠ 1 := fun h => hr.not_dvd_one (h ▸ hrn)
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_ne1
      have hpt : p ≤ t := (Nat.minFac_le_of_dvd hr.two_le hrn).trans hrt
      have hyp : y < p := by
        by_contra hle
        exact hny p ⟨by omega, hp⟩ (Nat.minFac_dvd n)
      refine ⟨⟨p, n / p⟩, ?_, Nat.mul_div_cancel' (Nat.minFac_dvd n)⟩
      simp only [P, Q, mem_sigma, mem_filter, mem_Icc, Nat.mem_primesLE]
      refine ⟨⟨⟨hpt, hp⟩, hyp⟩, ⟨⟨?_, Nat.div_le_div_right hnx⟩, fun q ⟨hqp, hq⟩ hqd => ?_⟩⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr
          (by rw [one_mul]; exact Nat.le_of_dvd (by omega) (Nat.minFac_dvd n))
      · have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
        have := Nat.minFac_le_of_dvd hq.two_le hqn
        omega
  rw [hnot, ← hbij, card_sigma] at hpart
  change Ry.card = Rt.card + ∑ p ∈ P, (Q p).card
  omega

/-! ### 3. The 3 Balanced Sub-Hypotheses and `main` -/

/-- Rough numbers up to 81,744,924,555,067 coprime to all primes ≤ 3,001 (431 primes). -/
def H1 : Prop :=
  ((Icc 1 81744924555067).filter fun n => ∀ p ∈ Nat.primesLE 3001, ¬ p ∣ n).card = 5715989265601

/-- Legendre prime-splitting tail over `3001 < p ≤ 10000` (798 primes; every argument `< p³`). -/
def H2 : Prop :=
  (∑ p ∈ (Nat.primesLE 10000).filter (3001 < ·),
    ((Icc 1 (81744924555067 / p)).filter fun m => ∀ q ∈ Nat.primesLE (p - 1), ¬ q ∣ m).card) =
    742174802669

/-- Legendre prime-splitting tail over `10000 < p ≤ 43399` (3,296 primes; every argument `≤ 8.17×10⁹ < p³`). -/
def H3 : Prop :=
  (∑ p ∈ (Nat.primesLE 43399).filter (10000 < ·),
    ((Icc 1 (81744924555067 / p)).filter fun m => ∀ q ∈ Nat.primesLE (p - 1), ¬ q ∣ m).card) =
    645979107065

private theorem main_from_parts {x y m t a b c d r : ℕ}
    (hym : y ≤ m) (hmt : m ≤ t) (ht : 1 ≤ t) (htx : t ≤ x)
    (h1 : ((Icc 1 x).filter fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n).card = a)
    (h2 : (∑ p ∈ (Nat.primesLE m).filter (y < ·),
      ((Icc 1 (x / p)).filter fun k => ∀ q ∈ Nat.primesLE (p - 1), ¬ q ∣ k).card) = b)
    (h3 : (∑ p ∈ (Nat.primesLE t).filter (m < ·),
      ((Icc 1 (x / p)).filter fun k => ∀ q ∈ Nat.primesLE (p - 1), ¬ q ∣ k).card) = c)
    (hpi : (Nat.primesLE t).card = d)
    (harith : r + 1 + b + c = a + d) :
    ((Icc 2 x).filter fun n => n.Prime ∨ t < n.minFac).card = r := by
  have hs1 := phi_split_primes (x := x) hym
  have hs2 := phi_split_primes (x := x) hmt
  have hk := kept_eq_phi_add_pi (x := x) ht htx
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1.H1
  convert main_from_parts (x := 81744924555067) (y := 3001) (m := 10000) (t := 43399)
      (a := 5715989265601) (b := 742174802669) (c := 645979107065) (d := 4525) (r := 4327835360391)
      (by omega) (by omega) (by omega) (by omega) h1 h2 h3 pi_43399 (by omega)

end OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1_H1_R1
