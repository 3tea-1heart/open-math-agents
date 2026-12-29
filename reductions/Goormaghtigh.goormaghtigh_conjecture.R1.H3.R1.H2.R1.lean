import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1
import Mathlib

/-!
# Binary lifts for equal repunits with one base two

Write R_n for the n-digit repunit polynomial. A solution has R_n(y)+1 = 2^m.
On the even residue class the divided difference of R_n is odd. On the
odd class reduction modulo four first forces n congruent to three modulo
four, which again makes the divided difference odd. Thus each starting
bit determines every further bit uniquely by a divisibility test.

The two remaining estimates concern the size of these explicitly generated
residues. Neither estimate quantifies over a candidate base.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H2_R1

open Goormaghtigh Finset

/-- After k tests the initial bit has been extended to k+1 bits. -/
private def liftBits (n bit : ℕ) : ℕ → ℕ
  | 0 => bit
  | k + 1 =>
    let r := liftBits n bit k
    if 2 ^ (k + 2) ∣ repunit r n + 1 then r else r + 2 ^ (k + 1)

private lemma step (x n : ℕ) : repunit x (n+1) = 1 + x * repunit x n := by
  simp only [repunit, sum_range_succ', mul_sum, pow_succ', pow_zero, add_comm]

private def slope (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => repunit x n + y * slope x y n

private lemma secant (x y n : ℕ) :
    repunit x n + y * slope x y n = repunit y n + x * slope x y n := by
  induction n with
  | zero => simp [slope, repunit]
  | succ n ih =>
    rw [step, step, slope]
    linear_combination y * ih

private lemma rep_mod {x y d : ℕ} (h : x ≡ y [MOD d]) (n : ℕ) :
    repunit x n ≡ repunit y n [MOD d] := by
  induction n with
  | zero => simp [repunit, Nat.ModEq]
  | succ n ih =>
    rw [step, step]
    exact (h.mul ih).add_left 1

private lemma rep_one {x d : ℕ} (h : x ≡ 1 [MOD d]) (n : ℕ) :
    repunit x n ≡ n [MOD d] := by
  simpa [repunit] using rep_mod h n

private lemma odd_length {y n : ℕ} (hy : Odd y) (hn : Odd n)
    (h : 4 ∣ repunit y n + 1) : n % 4 = 3 := by
  rw [Nat.odd_iff] at hy
  by_cases h1 : y % 4 = 1
  · have hm := rep_one (x := y) (d := 4) h1 n
    unfold Nat.ModEq at hm
    omega
  have h3 : y ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
  have aux (k : ℕ) : repunit y (2*k+1) ≡ 1 [MOD 4] := by
    induction k with
    | zero => simp [repunit, Nat.ModEq]
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, step, step]
      exact ((h3.mul ((h3.mul ih).add_left 1)).add_left 1).trans (by decide)
  obtain ⟨k, rfl⟩ := hn
  have hm := aux k
  unfold Nat.ModEq at hm
  omega

private lemma odd_slope {x y n : ℕ} (hx : Odd x) (hy : Odd y) (hn : n % 4 = 3) :
    Odd (slope x y n) := by
  have h1 : x ≡ 1 [MOD 2] := Nat.odd_iff.mp hx
  have h2 : y ≡ 1 [MOD 2] := Nat.odd_iff.mp hy
  have aux (k : ℕ) : slope x y (2*k+1) ≡ k [MOD 2] := by
    induction k with
    | zero => simp [slope, repunit, Nat.ModEq]
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, slope, slope]
      refine ((rep_one h1 _).add (h2.mul ((rep_one h1 _).add (h2.mul ih)))).trans ?_
      unfold Nat.ModEq
      omega
  have hm := aux (n/2)
  rw [show 2*(n/2)+1 = n by omega] at hm
  unfold Nat.ModEq at hm
  rw [Nat.odd_iff]
  omega

private lemma even_slope {x y n : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0)
    (hn : 2 ≤ n) : Odd (slope x y n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2, by omega⟩
  rw [slope, step, Nat.odd_iff]
  rw [Nat.add_mod, Nat.add_mod 1, Nat.mul_mod x, Nat.mul_mod y, hx, hy]
  simp

/-- For two bases of the same parity as a solution, testing the repunit
modulo a power of two is equivalent to testing the base itself. -/
private lemma root_test {y n m x : ℕ} (hn : 4 ≤ n)
    (hy : Odd y → n % 4 = 3) (he : repunit y n + 1 = 2 ^ m)
    (hx : x % 2 = y % 2) (j : ℕ) (hj : j ≤ m) :
    2 ^ j ∣ repunit x n + 1 ↔ x ≡ y [MOD 2 ^ j] := by
  have target : repunit y n + 1 ≡ 0 [MOD 2 ^ j] :=
    Nat.modEq_zero_iff_dvd.mpr (he.symm ▸ pow_dvd_pow 2 hj)
  constructor
  · intro hd
    have hr := Nat.ModEq.add_right_cancel' 1
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans target.symm)
    have hs : Odd (slope x y n) := by
      by_cases h : Odd y
      · exact odd_slope (Nat.odd_iff.mpr (hx.trans (Nat.odd_iff.mp h))) h (hy h)
      · rw [Nat.odd_iff] at h
        exact even_slope (by omega) (by omega) (by omega)
    have hc := (Nat.coprime_two_left.mpr hs).pow_left j
    apply Nat.ModEq.cancel_right_of_coprime hc
    apply Nat.ModEq.add_left_cancel hr.symm
    rw [secant x y n]
  · intro hc
    exact Nat.modEq_zero_iff_dvd.mp (((rep_mod hc n).add_right 1).trans target)

private lemma recover {y n m : ℕ} (hn : 4 ≤ n)
    (hy : Odd y → n % 4 = 3) (he : repunit y n + 1 = 2 ^ m)
    (k : ℕ) (hk : k < m) :
    liftBits n (y % 2) k = y % 2 ^ (k+1) := by
  induction k with
  | zero => simp [liftBits]
  | succ k ih =>
    have hbit : y % 2 ^ (k+1) % 2 = y % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
    rw [liftBits, ih (by omega)]
    have test := root_test hn hy he hbit (k+2) (by omega)
    have hlt : y % 2 ^ (k+1) < 2 ^ (k+2) :=
      (Nat.mod_lt _ (by positivity)).trans (Nat.pow_lt_pow_right (by decide) (by omega))
    unfold Nat.ModEq at test
    rw [Nat.mod_eq_of_lt hlt] at test
    split
    · exact test.mp (by assumption)
    · rename_i hfail
      have hne := mt test.mpr hfail
      rw [pow_succ 2 (k+1), Nat.mod_mul (a := 2 ^ (k+1)) (b := 2)] at hne ⊢
      rw [show y / 2 ^ (k+1) % 2 = 1 by
        by_contra h
        rw [show y / 2 ^ (k+1) % 2 = 0 by omega, mul_zero, add_zero] at hne
        exact hne rfl, mul_one]

/-- The lift starting at zero cannot stay below the leading-power threshold. -/
def H1 : Prop :=
  ∀ n m : ℕ, 4 ≤ n → n < m →
    2 ^ m ≤ (liftBits n 0 (m - 1)) ^ (n - 1)

/-- The lift starting at one has the same growth for lengths three modulo four. -/
def H2 : Prop :=
  ∀ n m : ℕ, 4 ≤ n → n < m → n % 4 = 3 →
    2 ^ m ≤ (liftBits n 1 (m - 1)) ^ (n - 1)

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1.H2 := by
  intro hzero hone y m n hy hn hm hpar _ hrep
  have he : repunit y n + 1 = 2 ^ m := by
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hodd : Odd y → n % 4 = 3 := by
    intro h
    apply odd_length h (hpar h)
    rw [he]
    exact pow_dvd_pow 2 (show 2 ≤ m by omega)
  have htop : y ^ (n-1) < 2 ^ m := by
    have hle : y ^ (n-1) ≤ repunit y n :=
      single_le_sum (f := fun i => y ^ i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))
    omega
  have hsmall : y < 2 ^ m := by
    apply lt_of_le_of_lt _ htop
    simpa using Nat.pow_le_pow_right (show 0 < y by omega) (show 1 ≤ n - 1 by omega)
  have hrec := recover hn hodd he (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hsmall] at hrec
  apply (not_le_of_gt htop)
  calc
    2 ^ m ≤ (liftBits n (y % 2) (m-1)) ^ (n-1) := by
      by_cases h : Odd y
      · rw [Nat.odd_iff.mp h]
        exact hone n m hn hm (hodd h)
      · rw [Nat.odd_iff] at h
        rw [show y % 2 = 0 by omega]
        exact hzero n m hn hm
    _ = y ^ (n-1) := by rw [hrec]

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H2_R1
