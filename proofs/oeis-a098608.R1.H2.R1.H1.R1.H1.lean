import OMAReductions.R_oeis_a098608_R1_H2_R1_H1_R1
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
  225074499, 5225074499, 4725074499, 9725074499, 2025425501, 7025425501, 2525425501, 7525425501,
  1425781249, 6425781249, 925781249, 5925781249, 4326025749, 9326025749, 4826025749, 9826025749,
  4026976249, 9026976249, 3526976249, 8526976249, 4427769251, 9427769251, 4927769251, 9927769251,
  2329218751, 7329218751, 2829218751, 7829218751, 1029780749, 6029780749, 1529780749, 6529780749,
  2229925501, 7229925501, 2729925501, 7729925501, 30425501, 5030425501, 4530425501, 9530425501,
  330473751, 5330473751, 830473751, 5830473751, 3031025749, 8031025749, 3531025749, 8531025749,
  1331524251, 6331524251, 831524251, 5831524251, 231976249, 5231976249, 4731976249, 9731976249,
  3132769251, 8132769251, 3632769251, 8632769251, 2433231249, 7433231249, 2933231249, 7933231249,
  4334619499, 9334619499, 4834619499, 9834619499, 234780749, 5234780749, 4734780749, 9734780749,
  134930501, 5134930501, 634930501, 5634930501, 4135119499, 9135119499, 4635119499, 9635119499,
  335430501, 5335430501, 4835430501, 9835430501, 2035473751, 7035473751, 1535473751, 6535473751,
  136524251, 5136524251, 4636524251, 9636524251, 137268751, 5137268751, 637268751, 5637268751,
  3037505001, 8037505001, 2537505001, 7537505001, 1037555001, 6037555001, 1537555001, 6537555001,
  38005001, 5038005001, 538005001, 5538005001, 4038055001, 9038055001, 3538055001, 8538055001,
  4238231249, 9238231249, 3738231249, 8738231249, 4038975749, 9038975749, 4538975749, 9538975749,
  4039026249, 9039026249, 3539026249, 8539026249, 2339619499, 7339619499, 1839619499, 6839619499 ]

set_option maxHeartbeats 4000000 in
private theorem verified : residues.all (sieve 6 (10^10)) = true := by decide +kernel

private theorem bounded (m : ℕ) (hm : m < 10000000000000000)
    (hr : m % 10000000000 ∈ residues) (hd : ∀ d ∈ Nat.digits 10 (m^2), d ≤ 1) :
    m = 1 :=
  sound 6 10 m hm hd (List.all_eq_true.mp verified _ hr)

end DecimalLift

theorem OMA.solution : OMA.R_oeis_a098608_R1_H2_R1_H1_R1.H1 := by
  intro m _ hm _ hr hd
  have he := DecimalLift.bounded m (by omega) hr hd
  exact ⟨0, by rw [he]; rfl⟩
