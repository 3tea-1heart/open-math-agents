import OMAReductions.R_mo_30590_R1

-- Reduction mo-30590.R1.H2.R2 of step mo-30590.R1.H2
-- Credit: @a458312

/-!
Large shifts in the second Hardy–Littlewood problem.
The parent reduction by @bigdegenenergy separates shifts through 68.
The earlier mod-210 split of this step treats shifts through 134.
Here H1 is the uniform finite window through 700, with no upper bound on n.
It can be checked by sieving offsets from a prime start and testing all
prefix lengths together, using the primes through 31.

With zero-based prime indexing P, it is enough to bound P i + P j by P (i+j) + 1.
For the first failing pair in lexicographic order, the final t gaps at i+j must
be shorter than both corresponding runs at i and at j. Moreover the next t gaps
after j must be shorter than the final t gaps at i. These comparisons hold
simultaneously for all t leaving the smaller prime above 69.
-/

namespace OMA.R_mo_30590_R1_H2_R2

def H1 : Prop :=
  ∀ m n : ℕ, 69 ≤ m → m ≤ 700 → m ≤ n →
    Nat.primeCounting (m+n) ≤ Nat.primeCounting m + Nat.primeCounting n

def H2 : Prop :=
  let P := Nat.nth Nat.Prime
  ∀ i j : ℕ, 701 < P i → i ≤ j →
    (∀ t : ℕ, 0 < t → t ≤ i → 69 < P (i-t) →
      P (i+j) - P (i+j-t) < min (P i - P (i-t)) (P j - P (j-t)) ∧
      P (j+t) - P j < P i - P (i-t)) →
    P i + P j ≤ P (i+j) + 1

lemma bounded (h : H1) (i j : ℕ) (hi : 69 < Nat.nth Nat.Prime i)
    (hu : Nat.nth Nat.Prime i ≤ 701) (hij : i ≤ j) :
    Nat.nth Nat.Prime i + Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime (i+j) + 1 := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hle := (Nat.nth_strictMono inf).monotone hij
  have e (k : ℕ) (hk : 0 < Nat.nth Nat.Prime k) :
      Nat.primeCounting (Nat.nth Nat.Prime k - 1) = k := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime k - 1 + 1) = k
    rw [Nat.sub_add_cancel hk, Nat.count_nth_of_infinite inf]
  have key := h (Nat.nth Nat.Prime i - 1) (Nat.nth Nat.Prime j - 1)
    (by omega) (by omega) (by omega)
  rw [e i (by omega), e j (by omega)] at key
  have bound := (Nat.count_le_iff_le_nth inf).mp key
  omega

lemma restricted (h1 : H1) (h2 : H2) (i j : ℕ) (hi : 69 < Nat.nth Nat.Prime i) (hij : i ≤ j) :
    Nat.nth Nat.Prime i + Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime (i+j) + 1 := by
  have mono := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).monotone
  induction i using Nat.strong_induction_on generalizing j with
  | h i outer =>
    by_cases small : Nat.nth Nat.Prime i ≤ 701
    · exact bounded h1 i j hi small hij
    induction j using Nat.strong_induction_on with
    | h j inner =>
      by_contra fail
      apply fail
      apply h2 i j (by omega) hij
      intro t ht hti hbase
      have left := outer (i-t) (by omega) j hbase (by omega)
      have across := outer (i-t) (by omega) (j+t) hbase (by omega)
      have right : Nat.nth Nat.Prime i + Nat.nth Nat.Prime (j-t) ≤
          Nat.nth Nat.Prime (i+j-t) + 1 := by
        rcases le_or_gt i (j-t) with he|he
        · rw [show i+j-t = i+(j-t) by omega]
          exact inner (j-t) (by omega) he
        · have base' := lt_of_lt_of_le hbase (mono (show i-t ≤ j-t by omega))
          rw [add_comm (Nat.nth Nat.Prime i), show i+j-t = j-t+i by omega]
          exact outer (j-t) (by omega) i base' he.le
      rw [show i-t+j = i+j-t by omega] at left
      rw [show i-t+(j+t) = i+j by omega] at across
      have up := mono (show i+j-t ≤ i+j by omega)
      have down := mono (show j ≤ j+t by omega)
      exact ⟨lt_min (by omega) (by omega), by omega⟩

theorem main : H1 → H2 → OMA.R_mo_30590_R1.H2 := by
  intro h1 h2 m n hm hmn
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hleft := Nat.le_nth_count inf (m+1)
  have hright := Nat.le_nth_count inf (n+1)
  have hij := Nat.count_monotone Nat.Prime (show m+1 ≤ n+1 by omega)
  have h := restricted h1 h2 _ _ (lt_of_lt_of_le (by omega) hleft) hij
  apply (Nat.count_le_iff_le_nth inf).mpr
  change m+n+1 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (m+1) + Nat.count Nat.Prime (n+1))
  omega

end OMA.R_mo_30590_R1_H2_R2
