import OMAReductions.R_Erdos382_erdos_382_parts_i_R2_H2_R1

-- Reduction Erdos382.erdos_382.parts.i.R2.H2.R1.H2.R1 of step Erdos382.erdos_382.parts.i.R2.H2.R1.H2
-- Credit: @winsid96

/-!
# Primes in the block immediately below a

Write p for the largest prime factor of a and h for the width. The block is [a-h, a-1].
An intermediate prime q satisfies h < q ≤ p. It divides a term precisely when
(a-1) mod q < h. Replacing q by its square detects a repeated factor.

We prove the desired escape unconditionally for 3 ≤ h < p with 2π(p) ≤ h and p² ∣ a.
For narrower blocks we separate the product of distinct intermediate primes from the
number whose squares occur. The square count is automatic if h³ ≥ 16a. The two remaining
bounds would force more than h/24 distinct primes above p for all sufficiently large
admissible anchors in the narrow range. They are sufficient conditions only.

The count uses the parent's three_pc_lt and Mathlib's bounds on the prime powers in
binomial coefficients. We use the same prime factorization method as the parent but
keep the individual large factors and extract their residues using Kummer's theorem.
-/

namespace OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H2_R1

open Nat Finset
open scoped Classical

/-- For narrower blocks, bound the product of distinct intermediate primes whose
residue windows contain the anchor. Each prime enters only once. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℕ, ∀ a : ℕ, A ≤ a → a.maxPrimeFac ^ 2 ∣ a →
    ∀ t : ℕ,
    let h : ℕ := 2 ^ t
    let p := a.maxPrimeFac
    h < p → a < h ^ m → h < 2 * (Nat.primesLE p).card →
      (h ^ h * ∏ q ∈ (Nat.primesLE p).filter (fun q => h < q ∧ (a - 1) % q < h), q) ^ 16 ≤
        a ^ (9 * h)

/-- Count intermediate primes whose squares have a multiple in the block.
Only widths below the cofactor bound are left here. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℕ, ∀ a : ℕ, A ≤ a → a.maxPrimeFac ^ 2 ∣ a →
    ∀ t : ℕ,
    let h : ℕ := 2 ^ t
    let p := a.maxPrimeFac
    h < p → a < h ^ m → h < 2 * (Nat.primesLE p).card →
      h ^ 3 < 16 * a → 16 * ((Nat.primesLE p).filter (fun q => h < q ∧ (a - 1) % (q ^ 2) < h)).card ≤ h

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

end

section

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

/-- Every large prime in the binomial coefficient gives an actual offset. -/
lemma larger_prime_offset {a h p q : ℕ} (hw : h < p) (ha : h < a)
    (hq : q ∈ ((a - 1).choose h).primeFactors) (hp : p < q) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧ p < (a - j).maxPrimeFac := by
  obtain ⟨pr, hd, pos⟩ := Nat.mem_primeFactors.mp hq
  have hit := carry_residue pr (hw.trans hp) (by omega : h ≤ a - 1)
    (by decide : 0 < 1) (pr.factorization_pos_of_dvd pos hd)
  rw [pow_one] at hit
  refine ⟨1 + (a - 1) % q, by omega, by omega, hp.trans_le ?_⟩
  apply Nat.le_maxPrimeFac (by omega) pr
  rw [← Nat.sub_sub]
  exact Nat.dvd_sub_mod _

end

section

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

end

section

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

end

section

/-- The cofactor of the multiple of q² determines q when q exceeds the block width.
This bound works without primality. -/
lemma square_windows {a h : ℕ} (hh : 0 < h) (ha : h < a)
    (S : Finset ℕ) (hit : ∀ q ∈ S, h < q ∧ (a - 1) % (q ^ 2) < h) :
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
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hit q hq).1.le 2)).trans (bound q)
    · intro q hq r hr eq
      rcases lt_trichotomy q r with lt | same | gt
      · exact (sep hq lt eq).elim
      · exact same
      · exact (sep hr gt eq.symm).elim
  rw [Nat.card_Icc, Nat.add_sub_cancel] at count
  exact (Nat.le_div_iff_mul_le (pow_pos hh _)).mp count

end

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1.H2 := by
  intro prodBound sqBound m hm
  obtain ⟨A, hA⟩ := prodBound m hm
  obtain ⟨B, hB⟩ := sqBound m hm
  refine ⟨max (max A B) (34 ^ m), ?_⟩
  intro a ha square t short width power
  let h : ℕ := 2 ^ t
  let p := a.maxPrimeFac
  have large : 34 ≤ h := by
    by_contra! small
    have : h ^ m ≤ 34 ^ m := Nat.pow_le_pow_left small.le _
    change a < h ^ m at power
    omega
  have hsq : h ^ 2 < a :=
    (Nat.pow_lt_pow_left width (by decide : (2 : ℕ) ≠ 0)).trans_le
      (Nat.le_of_dvd (by omega) square)
  let L := ((a - 1).choose h).primeFactors.filter (p < ·)
  have many : 0 < L.card := by
    by_cases thin : h < 2 * (Nat.primesLE p).card
    · have third := OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1.Details.three_pc_lt large
      have mass := hA a (by omega) square t width power thin
      let R := (Nat.primesLE p).filter (fun q => h < q ∧ (a - 1) % (q ^ 2) < h)
      have rare : 16 * R.card ≤ h := by
        by_cases small : h ^ 3 < 16 * a
        · exact hB a (by omega) square t width power thin small
        have few := square_windows (by omega : 0 < h) (show h < a from short) R
          (fun _ hq => (mem_filter.mp hq).2)
        apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < h) 2)
        rw [mul_assoc, ← pow_succ' h 2]
        change 16 * (R.card * h ^ 2) ≤ h ^ 3
        omega
      have : h < 24 * L.card := narrow_count (p := p) (by omega) hsq third mass rare
      omega
    · have : h < 2 * ((Nat.primesLE p).card + L.card) := wide_count (by omega) hsq p
      omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp many
  obtain ⟨hq, bigger⟩ := Finset.mem_filter.mp hq
  exact larger_prime_offset width short hq bigger

end OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H2_R1
