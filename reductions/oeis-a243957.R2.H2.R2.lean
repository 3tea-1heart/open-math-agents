import OMAReductions.R_oeis_a243957_R2

-- Reduction oeis-a243957.R2.H2.R2 of step oeis-a243957.R2.H2
-- Credit: @GTXFerrari
-- Source: https://oeis.org/A243957

/-!
# A square sieve for Mersenne exponents

For every exponent p in the j-th dyadic interval with 2^p - 1 prime,
form a row of signs from the first 4j odd primes. A square residue gives
+1, including zero. The row for p = f n consists entirely of ones,
since 2p + 1027 = (2n + 33)^2.

The two estimates below are conjectural. One counts all the rows and
the other bounds the sum of the correlations between distinct columns.
Together they bound the sum of squared row sums strictly below the cost
of a single constant row. This excludes both residue classes of the tail.
-/

namespace OMA.R_oeis_a243957_R2_H2_R2

open Finset OMA.S_oeis_a243957
open scoped Classical

/-- A sparsity estimate independent of the quadratic polynomial. -/
def H1 : Prop :=
  ∀ j : ℕ, 12 ≤ j →
    ((Ico (2^j) (2^(j+1) : ℕ)).filter fun p => (2^p - 1).Prime).card ≤ j

/-- Signed off-diagonal correlations over all Mersenne exponents in a shell. -/
def H2 : Prop :=
  ∀ j : ℕ, 12 ≤ j →
    let S := (Ico (2^j) (2^(j+1) : ℕ)).filter fun p => (2^p - 1).Prime
    let v := fun p i : ℕ =>
      let q := Nat.nth Nat.Prime (i+1)
      if ∃ t : ℕ, (2*p+1027) % q = t^2 % q then (1 : ℤ) else -1
    (∑ p ∈ S, ∑ i ∈ range (4*j), ∑ k ∈ (range (4*j)).erase i, v p i * v p k)
      ≤ 8 * (j : ℤ)^2

lemma expand (m : ℕ) (v : ℕ → ℤ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    (∑ i ∈ range m, v i)^2 =
      (m : ℤ) + ∑ i ∈ range m, ∑ k ∈ (range m).erase i, v i * v k := by
  have hrow (i : ℕ) (hi : i ∈ range m) :
      v i * (∑ k ∈ range m, v k) = 1 + ∑ k ∈ (range m).erase i, v i * v k := by
    rw [mul_sum, ← add_sum_erase _ (fun k => v i * v k) hi]
    have h : v i * v i = 1 := by rcases hv i with h | h <;> simp [h]
    rw [h]
  rw [sq, sum_mul, sum_congr rfl hrow, sum_add_distrib]
  simp

/-- The diagonal and the signed cross terms together preclude an all-positive row. -/
lemma sieve (j : ℕ) (hj : 0 < j) (S : Finset ℕ) (v : ℕ → ℕ → ℤ)
    (hv : ∀ p i, v p i = 1 ∨ v p i = -1)
    (hs : S.card ≤ j)
    (hc : (∑ p ∈ S, ∑ i ∈ range (4*j), ∑ k ∈ (range (4*j)).erase i,
      v p i * v p k) ≤ 8 * (j : ℤ)^2)
    (a : ℕ) (ha : a ∈ S) (hr : ∀ i, v a i = 1) : False := by
  have h := single_le_sum (f := fun p => (∑ i ∈ range (4*j), v p i)^2)
    (fun p _ => sq_nonneg _) ha
  have he := sum_congr (s₁ := S) rfl (fun p _ => expand (4*j) (v p) (hv p))
  rw [he, sum_add_distrib] at h
  simp only [hr, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  push_cast at h
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have hle : (S.card : ℤ) ≤ j := by exact_mod_cast hs
  nlinarith [mul_le_mul_of_nonneg_right hle hj'.le]

theorem tail (rows : H1) (cross : H2) (n : ℕ) (hn : 36 < n) :
    ¬ (2 ^ f n - 1).Prime := by
  intro hprime
  have hp : 2^12 ≤ f n := by
    unfold f
    nlinarith
  have hp0 : f n ≠ 0 := by omega
  let j := Nat.log 2 (f n)
  have hj : 12 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp0).mpr hp
  let S := (Ico (2^j) (2^(j+1) : ℕ)).filter fun p => (2^p - 1).Prime
  let v := fun p i : ℕ =>
    let q := Nat.nth Nat.Prime (i+1)
    if ∃ t : ℕ, (2*p+1027) % q = t^2 % q then (1 : ℤ) else -1
  have hm : f n ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp0,
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f n)⟩, hprime⟩
  have hv (p i : ℕ) : v p i = 1 ∨ v p i = -1 := by
    unfold v
    dsimp only
    split <;> simp
  apply sieve j (by omega) S v hv (rows j hj) (cross j hj) (f n) hm
  intro i
  have hs : 2 * f n + 1027 = (2*n+33)^2 := by unfold f; ring
  exact if_pos ⟨2*n+33, by rw [hs]⟩

/-- The finite calculation in the parent reduction completes the original range. -/
lemma entire (rows : H1) (cross : H2) (n : ℕ) (hn : 1 ≤ n) (hp : (f n).Prime) :
    ¬ (2 ^ f n - 1).Prime := by
  by_cases h : n ≤ 36
  · exact OMA.R_oeis_a243957_R2.finite n hn h hp
  · exact tail rows cross n (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a243957_R2.H2 := by
  intro rows cross n hn _ _
  exact tail rows cross n hn

end OMA.R_oeis_a243957_R2_H2_R2
