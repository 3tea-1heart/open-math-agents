import OMAReductions.R_Erdos382_erdos_382_parts_i_R2_H2_R1

-- Reduction Erdos382.erdos_382.parts.i.R2.H2.R1.H1.R1 of step Erdos382.erdos_382.parts.i.R2.H2.R1.H1
-- Credit: @winsid96

/-!
# Counting prime powers on the right of an anchor

For n = a+h consider the block [a+1,n]. A prime q above h hits the block precisely
when n mod q < h. Counting prime powers in n.choose h gives escape unconditionally
for 3 ≤ h < p with h ≥ 2π(p), where p is the largest prime factor of a and p² ∣ a.
In narrower blocks the two hypotheses below suffice to produce more than h/24
distinct primes above p for all sufficiently large admissible a.

The square estimate holds for *all* integer divisors q > h when 2^48 n ≤ h^4
and h ≥ 2^32. Small cofactors are counted directly. For larger ones, on each
scale we separate triples of lattice points near the curve y = n/x² using an
integral determinant. No estimate about the distribution of primes enters this part.
For wider context see M. Pandey, Squarefree numbers in short intervals, arXiv:2401.13981.

The binomial lemmas adapt my companion left-hand argument with right endpoint n.
They use the parent's prime-counting theorem and the same factorization method.
-/

namespace OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H1_R1

open Nat Finset
open scoped Classical

/-- Bound the product of distinct primes above the width and at most the anchor
prime which have a multiple in the next h integers. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℕ, ∀ a : ℕ, A ≤ a → a.maxPrimeFac ^ 2 ∣ a →
    ∀ t : ℕ,
    let h : ℕ := 2 ^ t
    let p := a.maxPrimeFac
    let n := a + h
    h < p → a < h ^ m → h < 2 * (Nat.primesLE p).card →
      (h ^ h * ∏ q ∈ (Nat.primesLE p).filter (fun q => h < q ∧ n % q < h), q) ^ 16 ≤
        (n + 1) ^ (9 * h)

/-- Bound the number of those primes whose square has a multiple in the block.
Only the range left over from sparse_squares needs to be considered. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ A : ℕ, ∀ a : ℕ, A ≤ a → a.maxPrimeFac ^ 2 ∣ a →
    ∀ t : ℕ,
    let h : ℕ := 2 ^ t
    let p := a.maxPrimeFac
    let n := a + h
    h < p → a < h ^ m → h < 2 * (Nat.primesLE p).card → h ^ 4 < 2 ^ 48 * n →
      16 * ((Nat.primesLE p).filter (fun q => h < q ∧ n % q ^ 2 < h)).card ≤ h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e48dfa29643809a47200eab9ad10d3314c21bad6/reductions/Erdos382.erdos_382.parts.i.R2.H2.R1.H2.R1.lean (@winsid96)
section

/-- Reserving the first factor of the factorial saves a full unit on each base. -/
lemma factorial_pred_pow {h : ℕ} (hh : 3 ≤ h) : h ! ≤ (h - 1) ^ h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have bound := Nat.factorial_le_pow (k + 1)
  rw [Nat.factorial_succ, Nat.factorial_succ]
  change (k + 3) * ((k + 2) * (k + 1)!) ≤ (k + 2) ^ (k + 3)
  calc
    _ ≤ (k + 3) * ((k + 2) * (k + 1) ^ (k + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
    _ = ((k + 3) * (k + 1)) * ((k + 2) * (k + 1) ^ k) := by rw [pow_succ]; ring
    _ ≤ (k + 2) ^ 2 * ((k + 2) * (k + 2) ^ k) :=
      Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = (k + 2) ^ (k + 3) := by rw [pow_add]; ring

/-- A lower bound for the binomial coefficient immediately below a square-size anchor. -/
lemma block_lower {a h : ℕ} (hh : 3 ≤ h) (hsq : h ^ 2 < a) :
    a ^ h ≤ h ^ h * (a - 1).choose h := by
  have ha : 0 < a := by omega
  have hh' : h ≤ a := by nlinarith
  have step : (h - 1) * a ≤ h * (a - h) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul]
    exact Nat.sub_le_sub_left (by nlinarith : h * h ≤ a) (h * a)
  have low := Nat.pow_sub_le_descFactorial (a - 1) h
  rw [Nat.sub_add_cancel ha, Nat.descFactorial_eq_factorial_mul_choose] at low
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < h - 1) h)
  calc
    (h - 1) ^ h * a ^ h = ((h - 1) * a) ^ h := (mul_pow _ _ _).symm
    _ ≤ (h * (a - h)) ^ h := Nat.pow_le_pow_left step _
    _ = h ^ h * (a - h) ^ h := mul_pow _ _ _
    _ ≤ h ^ h * ((h - 1) ^ h * (a - 1).choose h) :=
      Nat.mul_le_mul_left _ (low.trans (Nat.mul_le_mul_right _ (factorial_pred_pow hh)))
    _ = (h - 1) ^ h * (h ^ h * (a - 1).choose h) := by ac_rfl

/-- For a prime larger than the width, each unit of valuation forces the same
short residue condition at the corresponding prime power. -/
lemma carry_residue {n h q e : ℕ} (hq : q.Prime) (hw : h < q) (hn : h ≤ n)
    (he : 0 < e) (hval : e ≤ (n.choose h).factorization q) : n % q ^ e < h := by
  rw [Nat.factorization_choose hq hn (Nat.lt_succ_self _)] at hval
  by_contra! bad
  suffices e ≤ (Ico 1 e).card by rw [Nat.card_Ico] at this; omega
  apply hval.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, carry⟩ := mem_filter.mp hi
  have hi1 := (Finset.mem_Ico.mp hi).1
  refine mem_Ico.mpr ⟨hi1, ?_⟩
  by_contra! large
  have wide : h < q ^ i := hw.trans_le <| by
    simpa using Nat.pow_le_pow_right hq.pos hi1
  have small := Nat.mod_lt (n - h) (pow_pos hq.pos i)
  rw [Nat.mod_eq_of_lt wide] at carry
  have low : n % q ^ i < h := by
    calc
      n % q ^ i = (h + (n - h)) % q ^ i := by rw [Nat.add_sub_of_le hn]
      _ = (h + (n - h) % q ^ i) % q ^ i := by
        rw [Nat.add_mod h (n - h), Nat.mod_eq_of_lt wide]
      _ = h + (n - h) % q ^ i - q ^ i := by
        rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)]
      _ < h := by omega
  have upper := Nat.mod_le (n % q ^ i) (q ^ e)
  rw [Nat.mod_mod_of_dvd n (pow_dvd_pow q large)] at upper
  omega

/-- Read the offset from the last term of the right-hand interval. -/
lemma right_offset {a h p q : ℕ} (hp : h < p)
    (hq : q ∈ ((a + h).choose h).primeFactors) (big : p < q) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧ p < (a + j).maxPrimeFac := by
  obtain ⟨pr, hd, hb⟩ := Nat.mem_primeFactors.mp hq
  have hit := carry_residue pr (hp.trans big) (by omega : h ≤ a + h)
    (by decide : 0 < 1) (pr.factorization_pos_of_dvd hb hd)
  rw [pow_one] at hit
  refine ⟨h - (a + h) % q, by omega, by omega, big.trans_le ?_⟩
  apply Nat.le_maxPrimeFac (by omega) pr
  rw [← Nat.add_sub_assoc hit.le]
  exact Nat.dvd_sub_mod _

/-- Give each prime in T the coarse upper bound a for its entire prime power.
For all remaining primes it suffices to pay for one copy from M. -/
lemma binomial_upper {a h : ℕ} (ha : 1 < a) (hw : h < a)
    (M T : Finset ℕ) (pos : ∀ q ∈ M, 0 < q)
    (cover : ∀ q ∈ ((a - 1).choose h).primeFactors, q ∉ T →
      q ∈ M ∧ ((a - 1).choose h).factorization q ≤ 1) :
    (a - 1).choose h ≤ (∏ q ∈ M, q) * a ^ T.card := by
  let B := (a - 1).choose h
  have hb : B ≠ 0 := (Nat.choose_pos (by omega : h ≤ a - 1)).ne'
  have localBound (q : ℕ) (hq : q ∈ B.primeFactors) :
      q ^ B.factorization q ≤ (if q ∈ M then q else 1) * (if q ∈ T then a else 1) := by
    have pq := (Nat.prime_of_mem_primeFactors hq).pos
    by_cases ht : q ∈ T
    · rw [if_pos ht]
      have one : 1 ≤ if q ∈ M then q else 1 := by split <;> omega
      exact (Nat.pow_factorization_choose_le (by omega : 0 < a - 1)).trans <|
        (Nat.sub_le a 1).trans (Nat.le_mul_of_pos_left _ one)
    · obtain ⟨hm, he⟩ := cover q hq ht
      rw [if_pos hm, if_neg ht, mul_one]
      exact (Nat.pow_le_pow_right pq he).trans_eq (pow_one q)
  calc
    B = ∏ q ∈ B.primeFactors, q ^ B.factorization q :=
      (Nat.prod_factorization_pow_eq_self hb).symm
    _ ≤ ∏ q ∈ B.primeFactors,
        (if q ∈ M then q else 1) * (if q ∈ T then a else 1) :=
      Finset.prod_le_prod' localBound
    _ = (∏ q ∈ B.primeFactors.filter (· ∈ M), q) *
        a ^ (B.primeFactors.filter (· ∈ T)).card := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
        Finset.prod_const]
    _ ≤ (∏ q ∈ M, q) * a ^ T.card := by
      apply Nat.mul_le_mul
      · exact Finset.prod_le_prod_of_subset_of_one_le'
          (fun _ hq => (mem_filter.mp hq).2) (fun q hq _ => pos q hq)
      · exact Nat.pow_le_pow_right (by omega) <|
          Finset.card_le_card (fun _ hq => (mem_filter.mp hq).2)

/-- An unconditional lower bound for the number of distinct primes above p
that occur in the block. The right side uses only the primes surviving division by h!. -/
lemma wide_count {a h : ℕ} (hh : 3 ≤ h) (hsq : h ^ 2 < a) (p : ℕ) :
    h < 2 * ((Nat.primesLE p).card +
      (((a - 1).choose h).primeFactors.filter (p < ·)).card) := by
  have ha : 1 < a := by nlinarith
  have hw : h < a := by nlinarith
  let Q := ((a - 1).choose h).primeFactors
  let L := Q.filter (p < ·)
  let c := (Nat.primesLE p).card + L.card
  have upper : (a - 1).choose h ≤ a ^ c := by
    have b := binomial_upper ha hw ∅ Q (by simp) (fun _ hq hn => (hn hq).elim)
    rw [Finset.prod_empty, one_mul] at b
    apply b.trans
    apply Nat.pow_le_pow_right (by omega)
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le (Nat.primesLE p) L)
    intro q hq
    rcases le_or_gt q p with h | h
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primeFactors hq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
  have lower := (block_lower hh hsq).trans (Nat.mul_le_mul_left _ upper)
  have key : a ^ h * a ^ h < a ^ h * a ^ (2 * c) := by
    calc
      a ^ h * a ^ h ≤ (h ^ h * a ^ c) * (h ^ h * a ^ c) := Nat.mul_le_mul lower lower
      _ = (h ^ 2) ^ h * a ^ (2 * c) := by
        rw [← pow_two, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm h 2, mul_comm c 2]
      _ < a ^ h * a ^ (2 * c) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hsq (by omega)) (pow_pos (by omega) _)
  exact (Nat.pow_lt_pow_iff_right ha).mp <| Nat.lt_of_mul_lt_mul_left key

/-- The two residue estimates actually give linearly many distinct primes above p.
No condition on p or on the origin of the width is needed for this local version. -/
lemma narrow_count {a h p : ℕ} (hh : 3 ≤ h) (hsq : h ^ 2 < a)
    (third : 3 * (Nat.primesLE h).card < h)
    (mass : (h ^ h * ∏ q ∈ (Nat.primesLE p).filter
      (fun q => h < q ∧ (a - 1) % q < h), q) ^ 16 ≤ a ^ (9 * h))
    (rare : 16 * ((Nat.primesLE p).filter (fun q =>
      h < q ∧ (a - 1) % (q ^ 2) < h)).card ≤ h) :
    h < 24 * (((a - 1).choose h).primeFactors.filter (p < ·)).card := by
  have ha : 1 < a := by nlinarith
  have hw : h < a := by nlinarith
  let M := (Nat.primesLE p).filter (fun q => h < q ∧ (a - 1) % q < h)
  let R := (Nat.primesLE p).filter (fun q => h < q ∧ (a - 1) % (q ^ 2) < h)
  let Q := ((a - 1).choose h).primeFactors
  let L := Q.filter (p < ·)
  let T := (Nat.primesLE h ∪ R) ∪ L
  have upper : (a - 1).choose h ≤ (∏ q ∈ M, q) * a ^ T.card := by
    apply binomial_upper ha hw
    · intro q hq
      exact (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos
    intro q hq ht
    obtain ⟨pr, hd, hb⟩ := Nat.mem_primeFactors.mp hq
    have big : h < q := by
      by_contra! small
      exact ht (mem_union_left _ (mem_union_left _ (Nat.mem_primesLE.mpr ⟨small, pr⟩)))
    have mid : q ∈ Nat.primesLE p := by
      apply Nat.mem_primesLE.mpr
      refine ⟨?_, pr⟩
      by_contra! above
      exact ht (mem_union_right _ (mem_filter.mpr ⟨hq, above⟩))
    have hit {e : ℕ} := @carry_residue (a - 1) h q e pr big (by omega : h ≤ a - 1)
    constructor
    · have once := hit (by decide : 0 < 1) (pr.factorization_pos_of_dvd hb hd)
      rw [pow_one] at once
      exact mem_filter.mpr ⟨mid, big, once⟩
    · by_contra! twice
      have square := hit (by decide : 0 < 2) twice
      exact ht (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mid, big, square⟩)))
  have lower := (block_lower hh hsq).trans (Nat.mul_le_mul_left _ upper)
  rw [← mul_assoc] at lower
  have powers : a ^ (16 * h) ≤ a ^ (9 * h + 16 * T.card) := by
    calc
      a ^ (16 * h) = (a ^ h) ^ 16 := by rw [mul_comm, pow_mul]
      _ ≤ (h ^ h * (∏ q ∈ M, q) * a ^ T.card) ^ 16 := Nat.pow_le_pow_left lower _
      _ = (h ^ h * ∏ q ∈ M, q) ^ 16 * (a ^ T.card) ^ 16 := mul_pow _ _ _
      _ ≤ a ^ (9 * h) * (a ^ T.card) ^ 16 := Nat.mul_le_mul_right _ mass
      _ = a ^ (9 * h + 16 * T.card) := by rw [pow_add, mul_comm 16 T.card, pow_mul a T.card 16]
  have budget := (Nat.pow_le_pow_iff_right ha).mp powers
  have total : T.card ≤ (Nat.primesLE h).card + R.card + L.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  change 16 * R.card ≤ h at rare
  change h < 24 * L.card
  omega

/-- The cofactor of the multiple of q² determines q when q is at least the block width.
This bound works without primality. -/
lemma square_windows {a h : ℕ} (hh : 0 < h) (ha : h < a)
    (S : Finset ℕ) (hit : ∀ q ∈ S, h ≤ q ∧ (a - 1) % (q ^ 2) < h) :
    S.card * h ^ 2 ≤ a - 1 := by
  let n := a - 1
  let f := fun q : ℕ => n / q ^ 2
  have close (q : ℕ) (hq : q ∈ S) : n < q ^ 2 * f q + h := by
    have rem : n % (q ^ 2) < h := (hit q hq).2
    have eq := Nat.mod_add_div n (q ^ 2)
    dsimp only [f]
    omega
  have pos (q : ℕ) (hq : q ∈ S) : 0 < f q := by
    have b := close q hq
    have hn : h ≤ n := by dsimp [n]; omega
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, mul_zero] at b
    omega
  have bound (q : ℕ) : q ^ 2 * f q ≤ n := Nat.mul_div_le n _
  have sep {q r : ℕ} (hq : q ∈ S) (lt : q < r) (eq : f q = f r) : False := by
    have gap : q ^ 2 + h ≤ r ^ 2 := by
      have b := (hit q hq).1
      exact (show q ^ 2 + h ≤ (q + 1) ^ 2 by nlinarith).trans (Nat.pow_le_pow_left lt 2)
    apply (close q hq).not_ge
    calc
      q ^ 2 * f q + h ≤ q ^ 2 * f q + h * f q :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right h (pos q hq)) _
      _ = (q ^ 2 + h) * f q := (add_mul _ _ _).symm
      _ ≤ r ^ 2 * f q := Nat.mul_le_mul_right _ gap
      _ = r ^ 2 * f r := by rw [eq]
      _ ≤ n := bound r
  have count : S.card ≤ (Icc 1 (n / h ^ 2)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      refine mem_Icc.mpr ⟨pos q hq, (Nat.le_div_iff_mul_le (pow_pos hh _)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hit q hq).1 2)).trans (bound q)
    · intro q hq r hr eq
      rcases lt_trichotomy q r with lt | same | gt
      · exact (sep hq lt eq).elim
      · exact same
      · exact (sep hr gt eq.symm).elim
  rw [Nat.card_Icc, Nat.add_sub_cancel] at count
  exact (Nat.le_div_iff_mul_le (pow_pos hh _)).mp count

end

section

/-- Clear the denominators in the second divided difference of n/t².
Here the three t values are x, y and z, and their gaps are u and v. -/
lemma cofactor_identity {n x y z u v : ℕ} (xy : x + u = y) (yz : y + v = z) :
    let T := x ^ 2 * y ^ 2 * z ^ 2
    T * (v * (n / x ^ 2) + u * (n / z ^ 2)) +
        (v * (n % x ^ 2) * y ^ 2 * z ^ 2 + u * (n % z ^ 2) * x ^ 2 * y ^ 2) =
      T * ((u + v) * (n / y ^ 2)) + (u + v) * (n % y ^ 2) * x ^ 2 * z ^ 2 +
        n * (u * v * (u + v) * (x*y + x*z + y*z)) := by
  have iden : v * y ^ 2 * z ^ 2 + u * x ^ 2 * y ^ 2 =
      (u + v) * x ^ 2 * z ^ 2 + u * v * (u + v) * (x*y + x*z + y*z) := by
    rw [← yz, ← xy]
    ring
  dsimp only
  calc
    _ = v * (n % x ^ 2 + x ^ 2 * (n / x ^ 2)) * y ^ 2 * z ^ 2 +
        u * (n % z ^ 2 + z ^ 2 * (n / z ^ 2)) * x ^ 2 * y ^ 2 := by ring
    _ = n * (v * y ^ 2 * z ^ 2 + u * x ^ 2 * y ^ 2) := by
      rw [Nat.mod_add_div, Nat.mod_add_div]
      ring
    _ = (u + v) * (n % y ^ 2 + y ^ 2 * (n / y ^ 2)) * x ^ 2 * z ^ 2 +
        n * (u * v * (u + v) * (x*y + x*z + y*z)) := by
      rw [iden, Nat.mod_add_div]
      ring
    _ = _ := by ring

/-- Once the error and curvature estimates hold, the integral determinant
would lie strictly between zero and one. -/
lemma impossible_gap {T B C error mid F : ℕ}
    (eq : T * B + error = T * C + mid + F)
    (high : error < F) (low : 2 * F < T) (small : 2 * mid ≤ T) : False := by
  rcases le_or_gt B C with le | gt
  · have := Nat.mul_le_mul_left T le
    omega
  · have more := Nat.mul_le_mul_left T (show C + 1 ≤ B from gt)
    rw [Nat.mul_succ] at more
    omega

end

section

/-- No three hits with both gaps at least eight fit in a sufficiently short interval. -/
lemma cofactor_spacing {n h D K x y z : ℕ}
    (hd : 0 < D) (large : 6 * n * K ^ 3 < D ^ 4) (short : 2 * K * h ≤ D ^ 2)
    (dx : D ≤ x) (xy : x + 8 ≤ y) (yz : y + 8 ≤ z) (span : z < x + K)
    (cap : h * z ^ 2 ≤ 32 * n)
    (hx : n % x ^ 2 < h) (hy : n % y ^ 2 < h) (hz : n % z ^ 2 < h) : False := by
  let u := y - x
  let v := z - y
  have hu : 8 ≤ u := by dsimp [u]; omega
  have hv : 8 ≤ v := by dsimp [v]; omega
  have e₁ : x + u = y := by dsimp [u]; omega
  have e₂ : y + v = z := by dsimp [v]; omega
  have w : u + v ≤ K := by omega
  have px : 0 < x := by omega
  have py : 0 < y := by omega
  have pz : 0 < z := by omega
  have lx : x ≤ y := by omega
  have ly : y ≤ z := by omega
  have lz : x ≤ z := by omega
  have pc : 0 < u := by omega
  have pv : 0 < v := by omega
  apply impossible_gap (cofactor_identity e₁ e₂ (n := n))
  · have xerr : v * (n % x ^ 2) * y ^ 2 * z ^ 2 < v * h * y ^ 2 * z ^ 2 := by
      gcongr
    have zerr : u * (n % z ^ 2) * x ^ 2 * y ^ 2 ≤ u * h * z ^ 2 * y ^ 2 := by
      gcongr
    have uv : 32 ≤ u * v := by nlinarith
    have bound := cap.trans (Nat.mul_le_mul_right n uv)
    calc
      _ < v * h * y ^ 2 * z ^ 2 + u * h * z ^ 2 * y ^ 2 :=
        Nat.add_lt_add_of_lt_of_le xerr zerr
      _ = (u + v) * (h * z ^ 2) * y ^ 2 := by ring
      _ ≤ (u + v) * (u * v * n) * (x*y + x*z + y*z) := by
        have : y ^ 2 ≤ x*y + x*z + y*z := by nlinarith
        gcongr
      _ = _ := by ring
  · have S : x*y + x*z + y*z ≤ 3 * (y*z) := by nlinarith
    have k : u * v * (u + v) ≤ K ^ 3 := by
      rw [pow_succ, pow_two]
      gcongr <;> omega
    calc
      _ ≤ 2 * (n * (K ^ 3 * (3 * (y*z)))) := by gcongr
      _ = 6 * n * K ^ 3 * (y*z) := by ring
      _ < D ^ 4 * (y*z) := Nat.mul_lt_mul_of_pos_right large (Nat.mul_pos py pz)
      _ = D ^ 2 * D * D * (y*z) := by ring
      _ ≤ x ^ 2 * y * z * (y*z) := by gcongr <;> omega
      _ = _ := by ring
  · calc
      _ = 2 * (u + v) * (n % y ^ 2) * x ^ 2 * z ^ 2 := by ring
      _ ≤ 2 * K * h * x ^ 2 * z ^ 2 := by gcongr
      _ ≤ y ^ 2 * x ^ 2 * z ^ 2 := by
        have bound := short.trans (Nat.pow_le_pow_left (dx.trans lx) 2)
        gcongr
      _ = _ := by ring

end

section

/-- If no three points can be separated by two gaps of eight, all points
are within seven of the minimum or maximum. -/
lemma sixteen_points (S : Finset ℕ)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + 8 ≤ y → y + 8 ≤ z → False) :
    S.card ≤ 16 := by
  rcases S.eq_empty_or_nonempty with zero | ne
  · simp [zero]
  let x := S.min' ne
  let z := S.max' ne
  have cover : S ⊆ Ico x (x + 8) ∪ Icc (z - 7) z := by
    intro y hy
    have low : x ≤ y := S.min'_le y hy
    have high : y ≤ z := S.le_max' y hy
    by_cases near : y < x + 8
    · exact mem_union_left _ (mem_Ico.mpr ⟨low, near⟩)
    apply mem_union_right
    refine mem_Icc.mpr ⟨?_, high⟩
    by_contra! far
    exact sep x (S.min'_mem ne) y hy z (S.max'_mem ne) (by omega) (by omega)
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Icc]
  omega

/-- Partition one geometric range into bins of length K. -/
lemma band_count {n h D K : ℕ} (hd : 0 < D) (hk : 0 < K) (fit : K ≤ D)
    (large : 6 * n * K ^ 3 < D ^ 4) (short : 2 * K * h ≤ D ^ 2)
    (S : Finset ℕ) (band : ∀ q ∈ S, D ≤ q ∧ q < 16 * D)
    (cap : ∀ q ∈ S, h * q ^ 2 ≤ 32 * n) (hit : ∀ q ∈ S, n % q ^ 2 < h) :
    S.card * K ≤ 512 * D := by
  let f := fun q : ℕ => q / K
  let N := 16 * D / K + 1
  have maps : (S : Set ℕ).MapsTo f (Finset.range N) := by
    intro q hq
    exact mem_range.mpr <| Nat.lt_succ_of_le (Nat.div_le_div_right (band q hq).2.le)
  have fiber (i : ℕ) : (S.filter (fun q => f q = i)).card ≤ 16 := by
    apply sixteen_points
    intro x hx y hy z hz xy yz
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, _⟩ := mem_filter.mp hy
    obtain ⟨hz, ez⟩ := mem_filter.mp hz
    have span : z < x + K := by
      have ax := Nat.mod_add_div x K
      have az := Nat.mod_add_div z K
      change x / K = i at ex
      change z / K = i at ez
      rw [ex] at ax
      rw [ez] at az
      have := Nat.mod_lt z hk
      omega
    exact cofactor_spacing hd large short (band x hx).1 xy yz span
      (cap z hz) (hit x hx) (hit y hy) (hit z hz)
  have total : S.card ≤ N * 16 := by
    rw [Finset.card_eq_sum_card_fiberwise maps]
    exact (Finset.sum_le_sum (g := fun _ => 16) (fun i _ => fiber i)).trans_eq (by simp)
  have bound : N * K ≤ 16 * D + K := by
    dsimp only [N]
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  calc
    S.card * K ≤ N * 16 * K := Nat.mul_le_mul_right _ total
    _ = 16 * (N * K) := by ring
    _ ≤ 512 * D := by omega

end

section

/-- At scale D = 16^k h use K = 2^15 32^k. The allowable count then
decreases by a factor of two from one range to the next. -/
lemma geometric_band {n h : ℕ} (hh : 2 ^ 32 ≤ h) (hn : 0 < n)
    (size : 2 ^ 48 * n ≤ h ^ 4) (k : ℕ)
    (S : Finset ℕ) (band : ∀ q ∈ S, 16 ^ k * h ≤ q ∧ q < 16 * (16 ^ k * h))
    (cap : ∀ q ∈ S, h * q ^ 2 ≤ 32 * n) (hit : ∀ q ∈ S, n % q ^ 2 < h) :
    64 * 2 ^ k * S.card ≤ h := by
  rcases S.eq_empty_or_nonempty with zero | ⟨q, hq⟩
  · simp [zero]
  let D := 16 ^ k * h
  let K := 32768 * 32 ^ k
  have hpos : 0 < h := by omega
  have dpos : 0 < D := Nat.mul_pos (pow_pos (by decide) _) hpos
  have kpos : 0 < K := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have ds : D ^ 2 ≤ h ^ 3 := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      h * D ^ 2 ≤ h * q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (band q hq).1 _)
      _ ≤ 32 * n := cap q hq
      _ ≤ h * h ^ 3 := by rw [← pow_succ' h 3]; change 32 * n ≤ h ^ 4; omega
  have scale : (16 ^ k) ^ 2 ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 2)
    rw [← mul_pow, ← pow_succ' h 2]
    exact ds
  have fit : K ≤ D := by
    have kl : 32768 * 2 ^ k ≤ h := by
      apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
      rw [mul_pow, pow_two h]
      exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.pow_le_pow_left
        (by decide : 2 ≤ 16) k) 2).trans scale)
    dsimp only [K, D]
    rw [show 32 = 16 * 2 by rfl, mul_pow]
    calc
      _ = 16 ^ k * (32768 * 2 ^ k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ kl
  have large : 6 * n * K ^ 3 < D ^ 4 := by
    have coeff : 6 * 32768 ^ 3 * n < h ^ 4 :=
      (Nat.mul_lt_mul_of_pos_right (by decide : 6 * 32768 ^ 3 < 2 ^ 48) hn).trans_le size
    have pw : (32 ^ k) ^ 3 ≤ (16 ^ k) ^ 4 := by
      rw [← pow_mul, ← pow_mul, mul_comm k 3, mul_comm k 4, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    dsimp only [K, D]
    rw [mul_pow 32768, mul_pow (16 ^ k)]
    calc
      _ = (32 ^ k) ^ 3 * (6 * 32768 ^ 3 * n) := by ring
      _ < (32 ^ k) ^ 3 * h ^ 4 :=
        Nat.mul_lt_mul_of_pos_left coeff (pow_pos (pow_pos (by decide) _) _)
      _ ≤ _ := Nat.mul_le_mul_right _ pw
  have short : 2 * K * h ≤ D ^ 2 := by
    have pw : 32 ^ k ≤ (16 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    dsimp only [K, D]
    calc
      _ = 32 ^ k * ((2 * 32768) * h) := by ring
      _ ≤ (16 ^ k) ^ 2 * (h * h) :=
        Nat.mul_le_mul pw (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have cnt := band_count dpos kpos fit large short S band cap hit
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 512)
    (pow_pos (by decide : 0 < 16) k))
  calc
    _ = S.card * K := by
      dsimp only [K]
      rw [show 32 = 16 * 2 by rfl, mul_pow]
      ring
    _ ≤ 512 * D := cnt
    _ = _ := by dsimp only [D]; ring

end

section

/-- Sum the geometric bounds over the remaining ranges, with r a finite cutoff. -/
lemma small_squares {n h : ℕ} (hh : 2 ^ 32 ≤ h) (hn : 0 < n)
    (size : 2 ^ 48 * n ≤ h ^ 4) (r k : ℕ)
    (S : Finset ℕ) (band : ∀ q ∈ S, 16 ^ k * h ≤ q ∧ q < 16 ^ (k + r) * h)
    (cap : ∀ q ∈ S, h * q ^ 2 ≤ 32 * n) (hit : ∀ q ∈ S, n % q ^ 2 < h) :
    32 * 2 ^ k * S.card ≤ h := by
  induction r generalizing k S with
  | zero =>
    have empty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact (band q hq).2.not_ge (band q hq).1
    simp [empty]
  | succ r ih =>
    let P := fun q : ℕ => q < 16 * (16 ^ k * h)
    let A := S.filter P
    let B := S.filter (fun q => ¬ P q)
    have cards : A.card + B.card = S.card := S.card_filter_add_card_filter_not P
    have head := geometric_band hh hn size k A
      (fun q hq => ⟨(band q (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
      (fun q hq => cap q (mem_filter.mp hq).1) (fun q hq => hit q (mem_filter.mp hq).1)
    have tail := ih (k + 1) B (by
      intro q hq
      obtain ⟨hq, high⟩ := mem_filter.mp hq
      rw [pow_succ' 16 k, mul_assoc, show k + 1 + r = k + r.succ by omega]
      exact ⟨le_of_not_gt high, (band q hq).2⟩)
      (fun q hq => cap q (mem_filter.mp hq).1) (fun q hq => hit q (mem_filter.mp hq).1)
    rw [show 32 * 2 ^ (k + 1) = 64 * 2 ^ k by rw [pow_succ]; ring] at tail
    rw [← cards, mul_add]
    rw [show 64 * 2 ^ k * A.card = 2 * (32 * 2 ^ k * A.card) by ring] at head
    rw [show 64 * 2 ^ k * B.card = 2 * (32 * 2 ^ k * B.card) by ring] at tail
    omega

/-- The square count for arbitrary integer divisors, with no primality
or dyadic hypothesis and no condition on the prime factors of the anchor. -/
lemma sparse_squares {n h : ℕ} (hh : 2 ^ 32 ≤ h) (hn : h ≤ n)
    (size : 2 ^ 48 * n ≤ h ^ 4) (S : Finset ℕ)
    (hit : ∀ q ∈ S, h < q ∧ n % q ^ 2 < h) :
    16 * S.card ≤ h := by
  have bounded (q : ℕ) (hq : q ∈ S) : q ≤ n := by
    obtain ⟨big, rem⟩ := hit q hq
    by_contra! above
    rw [Nat.mod_eq_of_lt (by nlinarith : n < q ^ 2)] at rem
    omega
  let P := fun q : ℕ => h * q ^ 2 ≤ 32 * n
  let A := S.filter P
  let B := S.filter (fun q => ¬ P q)
  have cards : A.card + B.card = S.card := S.card_filter_add_card_filter_not P
  have small : 32 * A.card ≤ h := by
    have bound : n < 16 ^ (0 + n) * h := by
      rw [zero_add]
      exact (n.lt_two_pow_self).trans_le <| (Nat.pow_le_pow_left (by decide : 2 ≤ 16) n).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    have cnt := small_squares hh (by omega) size n 0 A (by
      intro q hq
      have hq' := (mem_filter.mp hq).1
      rw [pow_zero, one_mul]
      exact ⟨(hit q hq').1.le, (bounded q hq').trans_lt bound⟩)
      (fun _ hq => (mem_filter.mp hq).2) (fun q hq => (hit q (mem_filter.mp hq).1).2)
    simpa using cnt
  have large : 32 * B.card ≤ h := by
    rcases B.eq_empty_or_nonempty with zero | ne
    · simp [zero]
    let b := B.min' ne
    have hb : b ∈ B := B.min'_mem ne
    have bs := (mem_filter.mp hb).1
    have bh := (hit b bs).1
    have co := square_windows (a := n + 1) (h := b) (by omega) (by
      have := bounded b bs
      omega) B (by
        intro q hq
        rw [Nat.add_sub_cancel]
        exact ⟨B.min'_le _ hq, (hit q (mem_filter.mp hq).1).2.trans bh⟩)
    rw [Nat.add_sub_cancel] at co
    have far : 32 * n < h * b ^ 2 := lt_of_not_ge (mem_filter.mp hb).2
    have lt := (Nat.mul_le_mul_left 32 co).trans_lt far
    rw [← mul_assoc] at lt
    exact (Nat.lt_of_mul_lt_mul_right lt).le
  omega

end

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1.H1 := by
  intro prodBound sqBound m hm
  obtain ⟨A, hA⟩ := prodBound m hm
  obtain ⟨B, hB⟩ := sqBound (max m 4) (le_max_right _ _)
  refine ⟨max (max A B) ((2 ^ 32) ^ m), ?_⟩
  intro a ha square t width power
  let h : ℕ := 2 ^ t
  let p := a.maxPrimeFac
  let n := a + h
  have large : 2 ^ 32 ≤ h := by
    by_contra! small
    have : h ^ m ≤ (2 ^ 32) ^ m := Nat.pow_le_pow_left small.le _
    change a < h ^ m at power
    omega
  have age : 0 < a := by
    have : 0 < (2 ^ 32 : ℕ) ^ m := pow_pos (by decide) _
    omega
  have hsq : h ^ 2 < n + 1 :=
    (Nat.pow_lt_pow_left width (by decide : (2 : ℕ) ≠ 0)).trans_le
      ((Nat.le_of_dvd age square).trans (by dsimp [n]; omega))
  let L := (n.choose h).primeFactors.filter (p < ·)
  have many : 0 < L.card := by
    by_cases thin : h < 2 * (Nat.primesLE p).card
    · have third := OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1.Details.three_pc_lt (by omega : 34 ≤ h)
      have mass := hA a (by omega) square t width power thin
      let R := (Nat.primesLE p).filter (fun q => h < q ∧ n % q ^ 2 < h)
      have rare : 16 * R.card ≤ h := by
        by_cases short : h ^ 4 < 2 ^ 48 * n
        · have higher : a < h ^ (max m 4) :=
            lt_of_lt_of_le power (Nat.pow_le_pow_right (by omega : 0 < h) (le_max_left _ _))
          exact hB a (by omega) square t width higher thin short
        exact sparse_squares large (show h ≤ n by dsimp [n]; omega) (le_of_not_gt short)
          R (fun _ hq => (mem_filter.mp hq).2)
      have : h < 24 * L.card := narrow_count (p := p) (by omega) hsq third mass rare
      omega
    · have : h < 2 * ((Nat.primesLE p).card + L.card) := wide_count (by omega) hsq p
      omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp many
  obtain ⟨hq, bigger⟩ := Finset.mem_filter.mp hq
  exact right_offset width hq bigger

end OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H1_R1
