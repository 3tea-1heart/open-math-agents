import OMAReductions.R_OeisA262403_conjecture_3_R1

-- Reduction OeisA262403.conjecture_3.R1.H2.R2 of step OeisA262403.conjecture_3.R1.H2
-- Credit: @winsid96

/-!
# Which prime gaps skip triangular intervals?

For consecutive primes p < q put u = floor(sqrt(8p − 7)) and define v
similarly from q. The indices n for which p ≤ T(n) < q are exactly

    floor((u − 1)/2) < n ≤ floor((v − 1)/2).

So an empty interval requires a jump of at least three from u to v.
A jump of three skips an interval only from an even starting value.
The theorem count_empty counts all misses in a finite range by adding
the contributions of the consecutive prime pairs, including partial
ranges at both ends.

Here the first possible miss is (T(10000), T(10001)], so only q above
50015001 matters. Writing g = q − p, the bounds proved below give

* g² ≤ 2p rules out a miss.
* g² ≥ 8p forces a miss. This uses compositeness at the upper endpoint.
* In between, a jump of at least four requires 2g² > 9p.

H1 rules out the guaranteed misses. H2 and H3 control, respectively,
large jumps and the parity of three-step jumps in the remaining range.
All three assertions are open. The converse proves necessity as well.
-/

namespace OMA.R_OeisA262403_conjecture_3_R1_H2_R2

open Finset OeisA262403

/-- A uniform upper bound on the gap, independent of the position of
either prime relative to any triangular number. -/
def H1 : Prop :=
  ∀ i : ℕ,
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i + 1)
    50015001 < q → (q - p) ^ 2 < 8 * p

/-- Only the upper part of the intermediate range can jump four or more. -/
def H2 : Prop :=
  ∀ i : ℕ,
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i + 1)
    let u := Nat.sqrt (8 * (p - 1) + 1)
    let v := Nat.sqrt (8 * (q - 1) + 1)
    50015001 < q → (q - p) ^ 2 < 8 * p → 9 * p < 2 * (q - p) ^ 2 →
      v ≤ u + 3

/-- The obstruction remaining at a jump of exactly three is parity. -/
def H3 : Prop :=
  ∀ i : ℕ,
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i + 1)
    let u := Nat.sqrt (8 * (p - 1) + 1)
    let v := Nat.sqrt (8 * (q - 1) + 1)
    50015001 < q → (q - p) ^ 2 < 8 * p → 2 * p < (q - p) ^ 2 →
      v = u + 3 → u % 2 = 1

section

lemma square_identity (n : ℕ) : (2 * n + 1) ^ 2 = 8 * Nat.triangular n + 1 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  unfold Nat.triangular
  rw [show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring]
  omega

/-- The predecessor enforces strict inequality even at a triangular prime. -/
lemma below_iff (n p : ℕ) (hp : 0 < p) :
    Nat.triangular n < p ↔ n ≤ (Nat.sqrt (8 * (p - 1) + 1) - 1) / 2 := by
  have h : 2 * n + 1 ≤ Nat.sqrt (8 * (p - 1) + 1) ↔
      (2 * n + 1) ^ 2 ≤ 8 * (p - 1) + 1 := Nat.le_sqrt'
  rw [square_identity] at h
  have hs : 0 < Nat.sqrt (8 * (p - 1) + 1) := Nat.sqrt_pos.mpr (by omega)
  omega

lemma count_le (n i : ℕ) :
    primeCountTriangular n ≤ i ↔ n ≤ (Nat.sqrt (8 * (Nat.nth Nat.Prime i - 1) + 1) - 1) / 2 := by
  rw [← below_iff _ _ (Nat.prime_nth_prime i).pos]
  change Nat.count Nat.Prime (Nat.triangular n + 1) ≤ i ↔
    Nat.triangular n < Nat.nth Nat.Prime i
  exact Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

/-- All indices giving the count i + 1 lie in one explicit interval. -/
theorem plateau (n i : ℕ) :
    primeCountTriangular n = i + 1 ↔
      (Nat.sqrt (8 * (Nat.nth Nat.Prime i - 1) + 1) - 1) / 2 < n ∧
      n ≤ (Nat.sqrt (8 * (Nat.nth Nat.Prime (i + 1) - 1) + 1) - 1) / 2 := by
  have hlo := count_le n i
  have hhi := count_le n (i + 1)
  omega

lemma count_mono : Monotone primeCountTriangular := by
  intro a b hab
  exact (count_le _ _).mpr (hab.trans ((count_le b _).mp le_rfl))

lemma count_pos {n : ℕ} (h : 2 ≤ n) : 0 < primeCountTriangular n := by
  have h2 : 0 < primeCountTriangular 2 := by
    apply Nat.pos_of_ne_zero
    rw [ne_eq, primeCountTriangular, Nat.primeCounting_eq_zero_iff]
    decide
  exact h2.trans_le (count_mono h)

end

section

/-- Count the prime-free intervals (T(k), T(k+1)] for L ≤ k < N.
Each pair of consecutive primes contributes the length of one clipped
interval. Natural subtraction handles both clipping and empty ranges. -/
theorem count_empty (L N : ℕ) (hL : 2 ≤ L) :
    ((Ico L N).filter fun k =>
      primeCountTriangular k = primeCountTriangular (k + 1)).card =
    ∑ i ∈ range (primeCountTriangular N),
      (min N ((Nat.sqrt (8 * (Nat.nth Nat.Prime (i + 1) - 1) + 1) - 1) / 2) -
        max L ((Nat.sqrt (8 * (Nat.nth Nat.Prime i - 1) + 1) - 1) / 2 + 1)) := by
  let f (k : ℕ) := primeCountTriangular k - 1
  let A := (Ico L N).filter fun k =>
    primeCountTriangular k = primeCountTriangular (k + 1)
  have maps : Set.MapsTo f (↑A : Set ℕ) (↑(range (primeCountTriangular N)) : Set ℕ) := by
    intro k hk
    obtain ⟨hkL, hkN⟩ := mem_Ico.mp (mem_filter.mp hk).1
    have hpos := count_pos (hL.trans hkL)
    have hle := count_mono hkN.le
    apply mem_range.mpr
    unfold f
    omega
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro i _
  rw [← Nat.card_Ico]
  apply congrArg Finset.card
  ext k
  simp only [A, f, mem_filter, mem_Ico, max_le_iff, lt_min_iff]
  have hpos : L ≤ k → 0 < primeCountTriangular k := fun h => count_pos (hL.trans h)
  have h0 := plateau k i
  have h1 := plateau (k + 1) i
  omega

/-- A collision involving an index above the cutoff occurs exactly when
one of the ranges of equal counts reaches past the cutoff and has length
at least two. This includes collisions straddling the cutoff. -/
theorem tail_iff :
    OMA.R_OeisA262403_conjecture_3_R1.H2 ↔
      ∀ i : ℕ, 10000 < (Nat.sqrt (8 * (Nat.nth Nat.Prime (i + 1) - 1) + 1) - 1) / 2 →
        (Nat.sqrt (8 * (Nat.nth Nat.Prime (i + 1) - 1) + 1) - 1) / 2 ≤
          (Nat.sqrt (8 * (Nat.nth Nat.Prime i - 1) + 1) - 1) / 2 + 1 := by
  constructor
  · intro h i hi
    let b := (Nat.sqrt (8 * (Nat.nth Nat.Prime (i + 1) - 1) + 1) - 1) / 2
    by_contra! hlong
    have h0 : primeCountTriangular (b - 1) = i + 1 := by
      apply (plateau _ _).mpr
      unfold b
      omega
    have h1 : primeCountTriangular b = i + 1 := by
      apply (plateau _ _).mpr
      unfold b
      omega
    have he := h (b - 1) b (by unfold b; omega) (by unfold b; omega)
      (Or.inr hi) (h0.trans h1.symm)
    unfold b at he
    omega
  · intro h m n _ _ hmn he
    have hp : 0 < primeCountTriangular n := by
      rcases hmn with hm | hn
      · rw [← he]
        exact count_pos (by omega)
      · exact count_pos (by omega)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hm := (plateau m i).mp (he.trans hi)
    have hn := (plateau n i).mp hi
    have := h i (by omega)
    omega

end

section

lemma triangular_composite {n : ℕ} (hn : 3 ≤ n) : ¬ (Nat.triangular n).Prime := by
  intro hp
  have htwice : 2 * Nat.triangular n = n * (n + 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    unfold Nat.triangular
    omega
  have hlarge : n + 1 < Nat.triangular n := by
    have := Nat.mul_le_mul_right (n + 1) hn
    omega
  have hd : Nat.triangular n ∣ n * (n + 1) := by
    rw [← htwice]
    exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- If q does not get beyond the second triangular number after p, it
falls strictly short, since that triangular number is composite. -/
lemma short_of_no_skip {p q : ℕ} (hp : 0 < p) (hq : q.Prime)
    (hcut : 20003 ≤ Nat.sqrt (8 * (q - 1) + 1))
    (h : (Nat.sqrt (8 * (q - 1) + 1) - 1) / 2 ≤
      (Nat.sqrt (8 * (p - 1) + 1) - 1) / 2 + 1) :
    (q - p) ^ 2 < 8 * p := by
  let k := (Nat.sqrt (8 * (p - 1) + 1) - 1) / 2
  have hk : 3 ≤ k + 2 := by unfold k; omega
  have ht : Nat.triangular k < p := (below_iff _ _ hp).mpr le_rfl
  have hle : q ≤ Nat.triangular (k + 2) := by
    by_contra! hlt
    have := (below_iff _ _ hq.pos).mp hlt
    unfold k at this
    omega
  have hlt : q < Nat.triangular (k + 2) :=
    lt_of_le_of_ne hle fun e => triangular_composite hk (e ▸ hq)
  have he : Nat.triangular (k + 2) = Nat.triangular k + 2 * k + 3 := by
    nlinarith only [square_identity k, square_identity (k + 2)]
  have hg : q - p ≤ 2 * k + 1 := by omega
  calc
    (q - p) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hg 2
    _ = 8 * Nat.triangular k + 1 := square_identity k
    _ < 8 * p := by omega

end

section

/-- Large jumps in the integer square root force two different lower bounds
on the gap. This estimate is purely arithmetic and holds for any positive
endpoints, with no primality assumptions. -/
theorem gap_estimates {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let u := Nat.sqrt (8 * (p - 1) + 1)
    let v := Nat.sqrt (8 * (q - 1) + 1)
    (u + 3 ≤ v → 2 * p < (q - p) ^ 2) ∧
    (u + 4 ≤ v → 9 * p < 2 * (q - p) ^ 2) := by
  intro u v
  have hu : 1 ≤ u := Nat.sqrt_pos.mpr (by omega)
  have hupper : 8 * p ≤ (u + 1) ^ 2 + 6 := by
    have ht : 8 * (p - 1) + 1 < (u + 1) ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have hlower : v ^ 2 + 7 ≤ 8 * q := by
    have ht : v ^ 2 ≤ 8 * (q - 1) + 1 := Nat.sqrt_le' _
    omega
  have hgap : q ≤ (q - p) + p := by omega
  constructor
  · intro h
    have hg : 4 * u + 9 ≤ 8 * (q - p) := by
      nlinarith only [hupper, hlower, hgap, Nat.pow_le_pow_left h 2]
    nlinarith only [hu, hupper, Nat.pow_le_pow_left hg 2]
  · intro h
    have hg : 6 * u + 16 ≤ 8 * (q - p) := by
      nlinarith only [hupper, hlower, hgap, Nat.pow_le_pow_left h 2]
    nlinarith only [hu, hupper, Nat.pow_le_pow_left hg 2]

/-- A jump of three is admissible precisely from an odd starting value. -/
lemma parity_criterion {u v : ℕ} (hu : 1 ≤ u) :
    (v - 1) / 2 ≤ (u - 1) / 2 + 1 ↔
      v ≤ u + 3 ∧ (v = u + 3 → u % 2 = 1) := by
  omega

end

/-- T(10001) is the first right endpoint relevant to this tail. -/
lemma cutoff (q : ℕ) :
    50015001 < q ↔ 20003 ≤ Nat.sqrt (8 * (q - 1) + 1) := by
  rw [Nat.le_sqrt']
  omega

theorem converse (h : OMA.R_OeisA262403_conjecture_3_R1.H2) : H1 ∧ H2 ∧ H3 := by
  have aux (i : ℕ) (hq : 50015001 < Nat.nth Nat.Prime (i + 1)) :=
    tail_iff.mp h i (by have := (cutoff _).mp hq; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i p q hq
    exact short_of_no_skip (Nat.prime_nth_prime i).pos (Nat.prime_nth_prime (i + 1))
      ((cutoff _).mp hq) (aux i hq)
  · intro i p q u v hq _ _
    have hu : 1 ≤ u := Nat.sqrt_pos.mpr (by omega)
    exact ((parity_criterion hu).mp (aux i hq)).1
  · intro i p q u v hq _ _
    have hu : 1 ≤ u := Nat.sqrt_pos.mpr (by omega)
    exact ((parity_criterion hu).mp (aux i hq)).2

theorem main : H1 → H2 → H3 → OMA.R_OeisA262403_conjecture_3_R1.H2 := by
  intro h1 h2 h3
  apply tail_iff.mpr
  intro i hi
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i + 1)
  let u := Nat.sqrt (8 * (p - 1) + 1)
  let v := Nat.sqrt (8 * (q - 1) + 1)
  have hp : 0 < p := (Nat.prime_nth_prime i).pos
  have hq : 0 < q := (Nat.prime_nth_prime (i + 1)).pos
  have hcut : 50015001 < q := by
    apply (cutoff q).mpr
    unfold q
    omega
  have hg := h1 i hcut
  have hu : 1 ≤ u := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨hs, hl⟩ := gap_estimates hp hq
  apply (parity_criterion (v := v) hu).mpr
  constructor
  · by_contra! h
    exact (not_lt_of_ge (h2 i hcut hg (hl h))) h
  · intro he
    exact h3 i hcut hg (hs he.ge) he

end OMA.R_OeisA262403_conjecture_3_R1_H2_R2
