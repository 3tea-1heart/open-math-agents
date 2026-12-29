import OMAReductions.R_mo_432432_R2_H1_R1_H1_R1

/-!
For every z from 25 through 300, the quadratic factor of z³ + 1
has a prime divisor greater than 3 occurring exactly once. Removing
a factor of 3 cannot change this. No assumptions on z + 1 are needed.
-/

namespace QuadraticFactor432432

private def primes : List ℕ :=
  [601, 7, 19, 757, 271, 13, 19, 331, 7, 1123, 397, 13,
   31, 7, 1483, 7, 547, 1723, 13, 631, 7, 19, 7, 37,
   13, 19, 2551, 7, 919, 7, 2971, 13, 31, 3307, 7, 3541,
   7, 13, 3907, 37, 19, 7, 4423, 31, 13, 4831, 1657, 5113,
   7, 1801, 7, 5701, 1951, 6007, 6163, 43, 6481, 7, 2269, 19,
   37, 2437, 7, 13, 7, 8011, 8191, 2791, 43, 7, 13, 7,
   67, 3169, 31, 9901, 7, 10303, 7, 3571, 67, 11131, 19, 7,
   61, 7, 12211, 12433, 4219, 13, 7, 4447, 277, 13807, 31, 14281,
   13, 7, 43, 7, 5167, 19, 13, 5419, 337, 31, 7, 17293,
   97, 13, 79, 7, 6211, 7, 19183, 13, 19, 20023, 7, 20593,
   7, 7057, 127, 21757, 7351, 7, 22651, 7, 13, 23563, 73, 24181,
   7, 8269, 7, 13, 31, 26083, 26407, 7, 27061, 13, 9241, 28057,
   28393, 61, 7, 67, 7, 30103, 37, 10267, 31153, 643, 13, 7,
   31, 79, 19, 151, 7, 13, 7, 11719, 35533, 35911, 12097, 7,
   37057, 7, 37831, 37, 61, 19, 7, 13267, 7, 19, 13669, 41413,
   13, 7, 42643, 7, 43, 43891, 73, 13, 7, 79, 313, 46441,
   19, 13, 47743, 7, 19, 7, 31, 16651, 13, 211, 349, 73,
   7, 97, 13, 53593, 37, 7, 127, 7, 55933, 13, 67, 19,
   7, 19441, 7, 13, 19927, 60271, 60763, 7, 37, 7, 13, 43,
   103, 31, 7, 97, 7, 61, 19, 22447, 79, 7, 103, 13,
   43, 23497, 71023, 163, 7, 13, 7, 24571, 74257, 19, 25117, 1549,
   13, 7, 77563, 78121, 26227, 109, 7, 73, 7, 37, 27361, 82657,
   83233, 7, 84391, 7, 79, 86143, 43, 13, 7, 67, 7, 271]

-- For a composite below 300², its least prime factor divides 300!.
private lemma primeOfTest (q : ℕ) (large : 3 < q) (size : q < 300^2)
    (test : (q ≤ 300 ∧ q.Prime) ∨ Nat.gcd q (Nat.factorial 300) = 1) : q.Prime := by
  rcases test with h | h
  · exact h.2
  by_contra hn
  have sq := Nat.minFac_sq_le_self (show 0 < q by omega) hn
  have le : q.minFac ≤ 300 := by
    by_contra! hgt
    have := Nat.pow_le_pow_left (show 300 ≤ q.minFac by omega) 2
    omega
  have prime := Nat.minFac_prime (show q ≠ 1 by omega)
  have dvd := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial prime.pos le)
  rw [h] at dvd
  exact prime.ne_one (Nat.eq_one_of_dvd_one dvd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem check : ∀ i : Fin 276,
    let z := 25 + i.val
    let n := z^2 + 1 - z
    let q := primes[i.val]!
    3 < q ∧ q < 300^2 ∧ ((q ≤ 300 ∧ q.Prime) ∨ Nat.gcd q (Nat.factorial 300) = 1) ∧
      q ∣ n ∧ ¬ q^2 ∣ n := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem interval (z : ℕ) (lo : 24 < z) (hi : z ≤ 300) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ z^2 + 1 - z ∧ ¬ q^2 ∣ z^2 + 1 - z := by
  let i : Fin 276 := ⟨z - 25, by omega⟩
  have hz : z = 25 + i.val := by simp only [i]; omega
  rw [hz]
  have h := check i
  exact ⟨primes[i.val]!, primeOfTest _ h.1 h.2.1 h.2.2.1, h.1, h.2.2.2⟩

end QuadraticFactor432432

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H1_R1.H1 := by
  intro z d a b M hi lo hd _ _ _ _ eq _ _
  obtain ⟨q, hp, large, hq, once⟩ := QuadraticFactor432432.interval z lo hi
  have he : z^2 + 1 - z = M * d := by rw [← eq, Nat.add_sub_cancel]
  rw [he] at hq once
  have nd : ¬ q ∣ d := by
    intro h
    have := Nat.le_of_dvd (show 0 < d by omega) h
    omega
  exact ⟨q, hp, (hp.dvd_mul.mp hq).resolve_right nd,
    fun h => once (dvd_mul_of_dvd_left h d)⟩
