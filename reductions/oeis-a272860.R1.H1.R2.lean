import OMAReductions.R_oeis_a272860_R1

-- Reduction oeis-a272860.R1.H1.R2 of step oeis-a272860.R1.H1
-- Credit: @JJYYY-JJY

namespace OMA.R_oeis_a272860_R1_H1_R2

open Finset
open scoped Nat.Prime

/-- Explicit finite search window for both mixed counts.
For large q, the two terms in the Chebyshev upper bound for r times the
prime count are at most 2r/(2r+1) and 1/(2r+1) times q, respectively. -/
theorem prime_count_cap (r q : ℕ) (h : 2 ^ (4 * r + 2) ≤ q) : r * π q ≤ q := by
  have hone : 1 < (q : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : 4*r+2 ≠ 0)) h
  have hn : 0 ≤ (q : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ (4*r+2) ≤ q := by exact_mod_cast h
  have hroot : (r : ℝ) * (2*r+1) ≤ Real.sqrt q := by
    have hnat : r * (2*r+1) ≤ 2^(2*r+1) := by
      rw [pow_succ, two_mul, pow_add]
      have h2 : r + 1 ≤ 2^r := Nat.lt_two_pow_self
      nlinarith
    apply (Real.le_sqrt (by positivity) hn).mpr
    have hcast : (r : ℝ) * (2*r+1) ≤ 2^(2*r+1) := by exact_mod_cast hnat
    calc
      _ ≤ ((2 : ℝ) ^ (2*r+1))^2 := by gcongr
      _ = (2 : ℝ) ^ (4*r+2) := by rw [← pow_mul, show (2*r+1)*2=4*r+2 by omega]
      _ ≤ _ := hpow
  have hlog : (2*(r : ℝ)+1) * Real.log 2 ≤ Real.log (Real.sqrt q) := by
    have le := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at le
    rw [Real.log_sqrt hn]
    push_cast at le
    linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have denom : 0 < (2*(r : ℝ)+1) * Real.log 2 := by positivity
  have first : (r : ℝ) * (Real.log 4 * q / Real.log (Real.sqrt q)) ≤
      (2*r*(q : ℝ))/(2*r+1) := by
    calc
      _ ≤ (r : ℝ) * (Real.log 4 * q / ((2*r+1)*Real.log 2)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) denom hlog) (by positivity)
      _ = _ := by
        rw [show Real.log 4 = 2 * Real.log 2 by
          convert Real.log_pow 2 2 using 1 <;> norm_num]
        field_simp
  have second : (r : ℝ) * Real.sqrt q ≤ q / (2*r+1) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(r : ℝ)+1)).mpr
    calc
      _ = (r : ℝ)*(2*r+1) * Real.sqrt q := by ring
      _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = _ := Real.mul_self_sqrt hn
  have upper := Chebyshev.pi_le_log4_mul_div hone
  rw [Nat.floor_natCast] at upper
  have goal : (r : ℝ) * π q ≤ q := by
    calc
      _ ≤ (r : ℝ) * (Real.log 4 * q / Real.log (Real.sqrt q) + Real.sqrt q) :=
        mul_le_mul_of_nonneg_left upper (by positivity)
      _ ≤ 2*r*(q : ℝ)/(2*r+1) + q/(2*r+1) := by
        rw [mul_add]
        exact add_le_add first second
      _ = (q : ℝ) := by field_simp
  exact_mod_cast goal

theorem nonprime_rank (q : ℕ) (h : ¬ q.Prime) : π q = π (q-1) := by
  rw [Nat.primeCounting_sub_one]
  change Nat.count Nat.Prime (q+1) = Nat.count Nat.Prime q
  rw [Nat.count_succ, if_neg h, add_zero]

/-- The second summand is unrestricted in both A and B. All windows
are finite, even when the unrestricted summand is composite. -/
theorem mixed_finite (p : ℕ) (hp : 0 < p) (f : ℕ → ℕ) (hle : ∀ q, f q ≤ π q) :
    Finite {q : ℕ // p ≤ q ∧ p+q = π p * f q} := by
  have bound (q : {q : ℕ // p ≤ q ∧ p+q = π p * f q}) :
      q.val < 2 ^ (4 * π p + 2) := by
    by_contra! h
    have small := (Nat.mul_le_mul_left (π p) (hle q.val)).trans (prime_count_cap (π p) q.val h)
    have eq := q.property.2
    omega
  exact Finite.of_injective (fun q => (⟨q.val, bound q⟩ : Fin (2 ^ (4 * π p + 2))))
    (fun _ _ e => Subtype.ext (congrArg Fin.val e))

private theorem positive_excess (A B : ℕ → ℕ) (C : ℕ)
    (balance : ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      (∑ i ∈ range n, B i) ≤ (∑ i ∈ range n, A i) + C)
    (variation : ∀ K : ℕ, ∃ n : ℕ, K < ∑ i ∈ range n, Nat.dist (A i) (B i))
    (start : ℕ) : ∃ i ≥ start, B i < A i := by
  by_contra! tail
  let V (i : ℕ) := Nat.dist (A i) (B i)
  obtain ⟨m, hm⟩ := variation ((∑ i ∈ range start, V i) + (∑ i ∈ range start, A i) + C)
  obtain ⟨n, hmn, hn⟩ := balance (max m start)
  have large := lt_of_lt_of_le hm (sum_le_sum_of_subset (range_mono (le_of_max_le_left hmn)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_right hmn)
  have eq : (∑ i ∈ range k, V (start+i)) + (∑ i ∈ range k, A (start+i)) =
      ∑ i ∈ range k, B (start+i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have ab := tail (start+i) (by omega)
    simp only [V, Nat.dist_eq_sub_of_le ab, Nat.sub_add_cancel ab]
  change _ < ∑ i ∈ range (start+k), V i at large
  rw [sum_range_add] at large
  rw [sum_range_add, sum_range_add] at hn
  omega

/-- A signed balance estimate along an unbounded subsequence of prefixes.
The cumulative deficit of A relative to B returns below a fixed ceiling. -/
def H1 : Prop :=
  let A (i : ℕ) :=
    let p := Nat.nth Nat.Prime i
    Nat.card {q : ℕ // p ≤ q ∧ p+q = π p * π q}
  let B (i : ℕ) :=
    let p := Nat.nth Nat.Prime i
    Nat.card {q : ℕ // p ≤ q ∧ p+q = π p * π (q-1)}
  ∃ C : ℕ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
    (∑ i ∈ range n, B i) ≤ (∑ i ∈ range n, A i) + C

/-- The total variation of the signed balance is unbounded.
Equivalently the two mixed counts differ for infinitely many ranks. -/
def H2 : Prop :=
  let A (i : ℕ) :=
    let p := Nat.nth Nat.Prime i
    Nat.card {q : ℕ // p ≤ q ∧ p+q = π p * π q}
  let B (i : ℕ) :=
    let p := Nat.nth Nat.Prime i
    Nat.card {q : ℕ // p ≤ q ∧ p+q = π p * π (q-1)}
  ∀ K : ℕ, ∃ n : ℕ, K < ∑ i ∈ range n, Nat.dist (A i) (B i)

theorem main : H1 → H2 → OMA.R_oeis_a272860_R1.H1 := by
  rintro ⟨C, balance⟩ variation bound
  let A (i : ℕ) :=
    let p := Nat.nth Nat.Prime i
    Nat.card {q : ℕ // p ≤ q ∧ p+q = π p * π q}
  let B (i : ℕ) :=
    let p := Nat.nth Nat.Prime i
    Nat.card {q : ℕ // p ≤ q ∧ p+q = π p * π (q-1)}
  obtain ⟨i, hi, excess⟩ := positive_excess A B C balance variation bound
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime i
  have large : bound < p := by
    have : i + 2 ≤ p := Nat.add_two_le_nth_prime i
    omega
  by_contra no_pair
  have : Finite {q : ℕ // p ≤ q ∧ p+q = π p * π (q-1)} :=
    mixed_finite p hp.pos (fun q => π (q-1)) fun q => Nat.monotone_primeCounting (by omega)
  apply excess.not_ge
  let shift : {q : ℕ // p ≤ q ∧ p+q = π p * π q} →
      {q : ℕ // p ≤ q ∧ p+q = π p * π (q-1)} := fun q => by
    have h : ¬ q.val.Prime := fun hq =>
      no_pair ⟨p+q.val, p, q.val, by omega, hp, hq, q.property.1, rfl, q.property.2.symm⟩
    exact ⟨q.val, q.property.1, by rw [← nonprime_rank _ h]; exact q.property.2⟩
  apply Nat.card_le_card_of_injective shift
  intro x y e
  have he := congrArg Subtype.val e
  exact Subtype.ext he

end OMA.R_oeis_a272860_R1_H1_R2
