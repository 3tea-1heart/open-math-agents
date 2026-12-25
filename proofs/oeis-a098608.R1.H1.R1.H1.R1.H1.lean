import OMAReductions.R_oeis_a098608_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Decimal lifting, starting at the ten prescribed low digits. From a root r mod v
we only have to examine the ten values r + v*d. The next digit of the square
is already determined modulo 10*v, so a bad digit eliminates the whole subtree.
The terminal test looks above the recovered root's digits as well.
-/
namespace DecimalLift

private lemma shift {x : ℕ} (h : ∀ d ∈ Nat.digits 10 x, d ≤ 1) :
    x % 10 ≤ 1 ∧ ∀ d ∈ Nat.digits 10 (x / 10), d ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx] at h
  exact ⟨h _ (List.mem_cons_self ..), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

private lemma high {x : ℕ} (h : ∀ d ∈ Nat.digits 10 x, d ≤ 1) (i : ℕ) :
    ∀ d ∈ Nat.digits 10 (x / 10^i), d ≤ 1 := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (shift ih).2

private def obstruction : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => Nat.blt 1 (x % 10) || obstruction k (x / 10)

private lemma clean {x : ℕ} (h : ∀ d ∈ Nat.digits 10 x, d ≤ 1) (k : ℕ) :
    obstruction k x = false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have ht : Nat.blt 1 (x % 10) = false := by
      by_contra! hn
      exact (not_lt_of_ge (shift h).1) (Nat.blt_eq.mp (Bool.eq_true_of_not_eq_false hn))
    rw [obstruction, ht, ih (shift h).2]; rfl

private def sieve : ℕ → ℕ → ℕ → Bool
  | 0, v, r => r == 1 || obstruction 20 (r * r / v)
  | k+1, v, r => (List.range 10).all fun d =>
    let t := r + v * d
    Nat.blt 1 (t * t / v % 10) || sieve k (v * 10) t

private lemma sound (k i m : ℕ) (bound : m < 10^i * 10^k)
    (h : ∀ d ∈ Nat.digits 10 (m^2), d ≤ 1)
    (ok : sieve k (10^i) (m % 10^i) = true) : m = 1 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at bound
    rw [Nat.mod_eq_of_lt bound, sieve, ← sq, clean (high h i)] at ok
    simpa using ok
  | succ k ih =>
    rw [sieve] at ok
    have ht := List.all_eq_true.mp ok (m / 10^i % 10)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    dsimp only at ht
    rw [← Nat.mod_mul, ← sq] at ht
    apply ih (i+1)
    · rwa [pow_succ, mul_assoc, ← pow_succ']
    rw [pow_succ]
    rcases Bool.or_eq_true_iff.mp ht with bad | good
    · rw [← Nat.mod_mul_right_div_self, ← Nat.pow_mod, Nat.mod_mul_right_div_self] at bad
      exact False.elim ((Nat.not_lt_of_ge (shift (high h i)).1) (Nat.blt_eq.mp bad))
    · exact good

private def residues : List ℕ := [
  1, 5000000001, 500000001, 5500000001, 4300050001, 9300050001, 3800050001, 8800050001,
  2200124499, 7200124499, 2700124499, 7700124499, 4000281249, 9000281249, 4500281249, 9500281249,
  375501, 5000375501, 4500375501, 9500375501, 500001, 5000500001, 500500001, 5500500001,
  4300550001, 9300550001, 3800550001, 8800550001, 4101476249, 9101476249, 4601476249, 9601476249,
  3401525749, 8401525749, 3901525749, 8901525749, 302269251, 5302269251, 802269251, 5802269251,
  2204718751, 7204718751, 1704718751, 6704718751, 304875501, 5304875501, 4804875501, 9804875501,
  5000001, 5005000001, 505000001, 5505000001, 4305050001, 9305050001, 3805050001, 8805050001,
  3105280749, 8105280749, 2605280749, 7605280749, 2005375501, 7005375501, 2505375501, 7505375501,
  5500001, 5005500001, 505500001, 5505500001, 4305550001, 9305550001, 3805550001, 8805550001,
  2205973751, 7205973751, 2705973751, 7705973751, 4206024251, 9206024251, 4706024251, 9706024251,
  406476249, 5406476249, 906476249, 5906476249, 2206525749, 7206525749, 2706525749, 7706525749,
  1006944999, 6006944999, 1506944999, 6506944999, 6994999, 5006994999, 4506994999, 9506994999,
  4007269251, 9007269251, 4507269251, 9507269251, 4007444999, 9007444999, 3507444999, 8507444999,
  2007494999, 7007494999, 2507494999, 7507494999, 1107731249, 6107731249, 607731249, 5607731249,
  2109569499, 7109569499, 2609569499, 7609569499, 3409880501, 8409880501, 2909880501, 7909880501,
  2410069499, 7410069499, 1910069499, 6910069499, 1410280749, 6410280749, 1910280749, 6910280749 ]

set_option maxHeartbeats 4000000 in
private theorem verified : residues.all (sieve 6 (10^10)) = true := by decide +kernel

private theorem bounded (m : ℕ) (hm : m < 10000000000000000)
    (hr : m % 10000000000 ∈ residues) (hd : ∀ d ∈ Nat.digits 10 (m^2), d ≤ 1) :
    m = 1 :=
  sound 6 10 m hm hd (List.all_eq_true.mp verified _ hr)

end DecimalLift

theorem OMA.solution : OMA.R_oeis_a098608_R1_H1_R1_H1_R1.H1 := by
  intro m _ hm _ hr hd
  have he := DecimalLift.bounded m (by omega) hr hd
  exact ⟨0, by rw [he]; rfl⟩
