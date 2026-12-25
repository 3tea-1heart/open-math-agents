import OMAReductions.R_oeis_a098608_R1_H3_R1_H1_R1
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
  50000001, 5050000001, 550000001, 5550000001, 4250050001, 9250050001, 3750050001, 8750050001,
  2250124499, 7250124499, 2750124499, 7750124499, 2050281249, 7050281249, 1550281249, 6550281249,
  50375501, 5050375501, 4550375501, 9550375501, 50500001, 5050500001, 550500001, 5550500001,
  4250550001, 9250550001, 3750550001, 8750550001, 2151476249, 7151476249, 1651476249, 6651476249,
  1451525749, 6451525749, 951525749, 5951525749, 3252269251, 8252269251, 2752269251, 7752269251,
  4254718751, 9254718751, 4754718751, 9754718751, 254875501, 5254875501, 4754875501, 9754875501,
  55000001, 5055000001, 555000001, 5555000001, 4255050001, 9255050001, 3755050001, 8755050001,
  155280749, 5155280749, 655280749, 5655280749, 2055375501, 7055375501, 2555375501, 7555375501,
  55500001, 5055500001, 555500001, 5555500001, 4255550001, 9255550001, 3755550001, 8755550001,
  155973751, 5155973751, 4655973751, 9655973751, 2256024251, 7256024251, 1756024251, 6756024251,
  3356476249, 8356476249, 2856476249, 7856476249, 156525749, 5156525749, 4656525749, 9656525749,
  1456944999, 6456944999, 956944999, 5956944999, 4456994999, 9456994999, 4956994999, 9956994999,
  2057269251, 7057269251, 1557269251, 6557269251, 3457444999, 8457444999, 3957444999, 8957444999,
  2457494999, 7457494999, 1957494999, 6957494999, 3057731249, 8057731249, 3557731249, 8557731249,
  2159569499, 7159569499, 2659569499, 7659569499, 3359880501, 8359880501, 2859880501, 7859880501,
  2360069499, 7360069499, 1860069499, 6860069499, 4360280749, 9360280749, 3860280749, 8860280749 ]

set_option maxHeartbeats 4000000 in
private theorem verified : residues.all (sieve 6 (10^10)) = true := by decide +kernel

private theorem bounded (m : ℕ) (hm : m < 10000000000000000)
    (hr : m % 10000000000 ∈ residues) (hd : ∀ d ∈ Nat.digits 10 (m^2), d ≤ 1) :
    m = 1 :=
  sound 6 10 m hm hd (List.all_eq_true.mp verified _ hr)

end DecimalLift

theorem OMA.solution : OMA.R_oeis_a098608_R1_H3_R1_H1_R1.H1 := by
  intro m _ hm _ hr hd
  have he := DecimalLift.bounded m (by omega) hr hd
  exact ⟨0, by rw [he]; rfl⟩
