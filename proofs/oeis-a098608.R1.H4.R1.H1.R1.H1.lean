import OMAReductions.R_oeis_a098608_R1_H4_R1_H1_R1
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
  275074499, 5275074499, 4775074499, 9775074499, 2475425501, 7475425501, 1975425501, 6975425501,
  3375781249, 8375781249, 3875781249, 8875781249, 2276025749, 7276025749, 1776025749, 6776025749,
  1476976249, 6476976249, 976976249, 5976976249, 2377769251, 7377769251, 1877769251, 6877769251,
  379218751, 5379218751, 4879218751, 9879218751, 3479780749, 8479780749, 3979780749, 8979780749,
  2279925501, 7279925501, 2779925501, 7779925501, 4480425501, 9480425501, 4980425501, 9980425501,
  3280473751, 8280473751, 2780473751, 7780473751, 1081025749, 6081025749, 581025749, 5581025749,
  3381524251, 8381524251, 3881524251, 8881524251, 2281976249, 7281976249, 2781976249, 7781976249,
  1182769251, 6182769251, 682769251, 5682769251, 483231249, 5483231249, 4983231249, 9983231249,
  4384619499, 9384619499, 4884619499, 9884619499, 2284780749, 7284780749, 2784780749, 7784780749,
  84930501, 5084930501, 584930501, 5584930501, 4085119499, 9085119499, 4585119499, 9585119499,
  385430501, 5385430501, 4885430501, 9885430501, 4085473751, 9085473751, 4585473751, 9585473751,
  2086524251, 7086524251, 2586524251, 7586524251, 3187268751, 8187268751, 2687268751, 7687268751,
  2487505001, 7487505001, 2987505001, 7987505001, 1487555001, 6487555001, 987555001, 5987555001,
  488005001, 5488005001, 4988005001, 9988005001, 3488055001, 8488055001, 3988055001, 8988055001,
  1188231249, 6188231249, 1688231249, 6688231249, 1488975749, 6488975749, 1988975749, 6988975749,
  1089026249, 6089026249, 1589026249, 6589026249, 2389619499, 7389619499, 1889619499, 6889619499 ]

set_option maxHeartbeats 4000000 in
private theorem verified : residues.all (sieve 6 (10^10)) = true := by decide +kernel

private theorem bounded (m : ℕ) (hm : m < 10000000000000000)
    (hr : m % 10000000000 ∈ residues) (hd : ∀ d ∈ Nat.digits 10 (m^2), d ≤ 1) :
    m = 1 :=
  sound 6 10 m hm hd (List.all_eq_true.mp verified _ hr)

end DecimalLift

theorem OMA.solution : OMA.R_oeis_a098608_R1_H4_R1_H1_R1.H1 := by
  intro m _ hm _ hr hd
  have he := DecimalLift.bounded m (by omega) hr hd
  exact ⟨0, by rw [he]; rfl⟩
