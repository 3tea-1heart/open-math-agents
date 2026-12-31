import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1
import Mathlib

-- Reduction Erdos1108.erdos_1108.parts.i.R1.H1.R3 of step Erdos1108.erdos_1108.parts.i.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R3

open Finset

/- For a support with maximum n, keep just the digits above n/2.
Their sum A determines the only possible root, since the deleted
digits weigh at most 2 (n/2)! and A is at least n!.

If the minimum is at most n/3, the candidate square has a strictly
positive small remainder at each of four consecutive factorial
levels. Its contribution alone grows quartically. An aggregate
quadratic bound suffices even though the aggregate ignores the
digits between these four levels and the top half.

For a large minimum b, dividing by b! leaves a sum of rising
factorials. Modulo a divisor of b+1+r these become signed falling
factorials. For r different from one their sum cannot vanish in
the integers. Odd valuations thus rule out a family of minima
without any restriction on the length of the support. -/

/-- An upper-half counting estimate. Round each upper string up to a square.
Only count hits in a short window. Weight a hit by four capped reciprocal
residues at levels starting near n/3. A zero residue contributes zero by
natural division. No lower string or representation test occurs here. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    (∑ T ∈ (Ioo (n/2) n).powerset,
      let a := n.factorial + ∑ i ∈ T, i.factorial
      let x := ((a-1).sqrt+1)^2
      if x ≤ a + 2*(n/2).factorial then
        ∏ j ∈ range 4, let f := (n/3+j+1).factorial; min (n/3-1) (f / (x % f))
      else 0) ≤ C*n^2

/-- Local obstruction for large initial indices left over after the
signed falling factorial test. Only a bounded prefix and a finite
square-residue calculation are involved for each b. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    (∀ p r : ℕ, Odd (b.factorial.factorization p) → p ∣ b+1+r → r ≠ 1 →
      p ≤ (r+1).factorial) →
    ∃ t : ℕ, b < t ∧ t ≤ 2*b ∧
      ∀ U ∈ (Ioo b t).powerset, ∀ y ∈ range t.factorial,
        ¬ y^2 ≡ b.factorial + ∑ i ∈ U, i.factorial [MOD t.factorial]


lemma factBound (k : ℕ) :
    ∑ i ∈ range (k+1), i.factorial ≤ 2*k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hk : k = 0
    · subst k
      simp
    have hh : 2 * k.factorial ≤ (k + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

lemma block (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ, mul_left_comm]
    exact Nat.mul_le_mul (by omega) ih

lemma lowBound {S : Finset ℕ} {k : ℕ} (hs : ∀ i ∈ S, i ≤ k) :
    ∑ i ∈ S, i.factorial ≤ 2*k.factorial := by
  refine le_trans ?_ (factBound k)
  exact sum_le_sum_of_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hs i hi)))


lemma cut_sandwich {S : Finset ℕ} {n k : ℕ} (hn : n ∈ S) (hmax : ∀ i ∈ S, i ≤ n)
    (hk : k < n) :
    ∃ T ∈ (Ioo k n).powerset,
      let a := n.factorial + ∑ i ∈ T, i.factorial
      a ≤ ∑ i ∈ S, i.factorial ∧ (∑ i ∈ S, i.factorial) ≤ a + 2*k.factorial ∧
      (k+1).factorial ∣ a := by
  let U := S.filter (fun i => k < i)
  have hnu : n ∈ U := mem_filter.mpr ⟨hn, hk⟩
  refine ⟨U.erase n, mem_powerset.mpr ?_, ?_⟩
  · intro i hi
    obtain ⟨hi', hu⟩ := mem_erase.mp hi
    obtain ⟨his, hki⟩ := mem_filter.mp hu
    exact mem_Ioo.mpr ⟨hki, lt_of_le_of_ne (hmax i his) hi'⟩
  · have dec : (∑ i ∈ U, i.factorial) +
        (∑ i ∈ S with ¬k < i, i.factorial) = ∑ i ∈ S, i.factorial :=
      sum_filter_add_sum_filter_not S (fun i => k < i) Nat.factorial
    have low := lowBound (k := k) (S := S.filter (fun i => ¬k < i))
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    dsimp only
    rw [add_sum_erase U Nat.factorial hnu]
    refine ⟨by omega, by omega, ?_⟩
    exact dvd_sum fun i hi => Nat.factorial_dvd_factorial (mem_filter.mp hi).2

/-- There is at most one square in the retained interval.
Rounding up from a minus one includes the case of a square endpoint. -/
lemma square_window {n k a m : ℕ} (hk : k+k ≤ n) (ha : n.factorial ≤ a)
    (hlo : a ≤ m^2) (hhi : m^2 ≤ a + 2*k.factorial) :
    (a-1).sqrt + 1 = m := by
  have hp := Nat.factorial_pos n
  have hkm : k.factorial ≤ (a-1).sqrt + 1 := by
    have b : k.factorial * k.factorial ≤ a :=
      (block k k).trans ((Nat.factorial_le hk).trans ha)
    have bb := Nat.lt_succ_sqrt (a-1)
    rw [Nat.succ_eq_add_one] at bb
    by_contra! h
    have := Nat.mul_self_lt_mul_self h
    omega
  have hm : (a-1).sqrt < m := Nat.sqrt_lt.mpr (by rw [sq] at hlo; omega)
  have hbe : a ≤ ((a-1).sqrt + 1)^2 := by
    have h := Nat.lt_succ_sqrt (a-1)
    rw [Nat.succ_eq_add_one] at h
    rw [sq]
    omega
  by_contra h
  have ss : ((a-1).sqrt + 1 + 1)^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith


lemma small_digits {j : ℕ} (hj : 2 ≤ j) {S : Finset ℕ} (h : ∀ i ∈ S, i ≤ j) :
    (∑ i ∈ S, i.factorial) < (j+1).factorial ∧
    (j-1)*(∑ i ∈ S, i.factorial) ≤ (j+1).factorial := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have H : (∑ i ∈ S, i.factorial) ≤ 2*r.factorial + (r+1).factorial := by
    calc
      _ ≤ ∑ i ∈ range (r+1+1), i.factorial :=
        sum_le_sum_of_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (h i hi)))
      _ ≤ _ := by rw [sum_range_succ]; exact Nat.add_le_add_right (factBound r) _
  have hr : 1 ≤ r := by omega
  have H' : (∑ i ∈ S, i.factorial) ≤ (r+3)*r.factorial := H.trans (by
    rw [Nat.factorial_succ]; exact le_of_eq (by ring))
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.succ_sub_one]
  rw [← mul_assoc]
  constructor
  · exact H'.trans_lt (Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.factorial_pos r))
  · refine (Nat.mul_le_mul_left r H').trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)

/-- Modulo the next factorial only the low digits survive.
The digit at b keeps this remainder strictly positive. -/
lemma remainder_weight {S : Finset ℕ} {j b : ℕ} (hj : 2 ≤ j) (hb : b ∈ S)
    (hbj : b ≤ j) :
    j-1 ≤ (j+1).factorial / ((∑ i ∈ S, i.factorial) % (j+1).factorial) := by
  let L := S.filter (fun i => i ≤ j)
  have hd : (j+1).factorial ∣ ∑ i ∈ S with ¬i ≤ j, i.factorial :=
    dvd_sum fun i hi => Nat.factorial_dvd_factorial (lt_of_not_ge (mem_filter.mp hi).2)
  have dec : (∑ i ∈ L, i.factorial) + (∑ i ∈ S with ¬i ≤ j, i.factorial) =
      ∑ i ∈ S, i.factorial :=
    sum_filter_add_sum_filter_not S (fun i => i ≤ j) Nat.factorial
  obtain ⟨hu, hv⟩ := small_digits (S := L) hj (fun i hi => (mem_filter.mp hi).2)
  have hp : 0 < ∑ i ∈ L, i.factorial :=
    (Nat.factorial_pos b).trans_le
      (single_le_sum (f := Nat.factorial) (fun i _ => Nat.zero_le _) (mem_filter.mpr ⟨hb, hbj⟩ : b ∈ L))
  rw [← dec, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hu]
  exact (Nat.le_div_iff_mul_le hp).mpr hv

/-- Every genuine hit with a low digit saturates all four caps.
For large n it alone would exceed the entire allowance. -/
lemma four_weights {n C : ℕ} (hn : 48*C+24 ≤ n) {S : Finset ℕ} {b : ℕ}
    (hb : b ∈ S) (hbj : b ≤ n/3) :
    C*n^2 < ∏ j ∈ range 4,
      min (n/3-1) ((n/3+j+1).factorial / ((∑ i ∈ S, i.factorial) % (n/3+j+1).factorial)) := by
  let q := n/3-1
  have hq : 16*C < q := by unfold q; omega
  have hq' : n ≤ 4*q := by unfold q; omega
  have hq2 : 16*C < q^2 := hq.trans_le (by nlinarith)
  calc
    _ ≤ C*(4*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq' _)
    _ = 16*C*q^2 := by ring
    _ < q^2*q^2 := Nat.mul_lt_mul_of_pos_right hq2 (by omega)
    _ = ∏ _j ∈ range 4, q := by rw [prod_const, card_range, ← pow_add]
    _ ≤ _ := by
      refine prod_le_prod' (fun j _ => le_min le_rfl (le_trans ?_ (remainder_weight (j := n/3+j)
        (by omega) hb (by omega))))
      unfold q
      omega


lemma desc_bound (r i : ℕ) : r.descFactorial i ≤ r.factorial := by
  induction r generalizing i with
  | zero => cases i <;> simp [Nat.descFactorial_succ]
  | succ r ih =>
    cases i with
    | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos (r+1))
    | succ i =>
      have h : (r+1).descFactorial (i+1) = (r+1)*r.descFactorial i := by
        clear ih
        induction i with
        | zero => simp [Nat.descFactorial_succ]
        | succ i hi =>
          rw [Nat.descFactorial_succ, hi, Nat.descFactorial_succ r i,
            show r+1-(i+1) = r-i by omega]
          ring
      rw [h, Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (ih i)

/-- Reduction at a negative integer changes a rising factorial into
a signed falling factorial, including all indices past its first zero. -/
lemma shift_mod {n p r : ℕ} (hr : p ∣ n+1+r) (i : ℕ) :
    ((n+1).ascFactorial i : ℤ) ≡ (-1)^i * (r.descFactorial i : ℤ) [ZMOD p] := by
  have hbase : ((n+1 : ℕ) : ℤ) ≡ -(r : ℤ) [ZMOD p] := by
    have h := Int.natCast_dvd_natCast.mpr hr
    rw [Int.modEq_iff_dvd]
    rw [show -(r : ℤ) - (↑(n + 1 : ℕ) : ℤ) = -(↑(n+1+r : ℕ) : ℤ) by push_cast; ring]
    exact dvd_neg.mpr h
  induction i with
  | zero => simp
  | succ i ih =>
    have h := (hbase.add_right (i : ℤ)).mul ih
    rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add]
    refine h.trans ?_
    have heq : (-(r : ℤ) + i) * ((-1)^i * (r.descFactorial i : ℤ)) =
        (-1)^(i+1) * (r.descFactorial (i+1) : ℤ) := by
      by_cases hi : i ≤ r
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hi, pow_succ]
        ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : r < i),
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : r < i+1)]
        simp
    rw [heq]

lemma odd_forces {n m q p : ℕ} (he : n.factorial * q = m^2)
    (hp : Odd (n.factorial.factorization p)) : p ∣ q := by
  by_contra h
  have hq : q ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have e := congrArg (fun t : ℕ => t.factorization p) he
  simp only [Nat.factorization_mul n.factorial_ne_zero hq, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul] at e
  obtain ⟨a, ha⟩ := hp
  omega


lemma desc_dvd (r i : ℕ) (hi : i ≠ 0) : r ∣ r.descFactorial i := by
  induction i with
  | zero => contradiction
  | succ i ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : i = 0
    · simp [h]
    exact dvd_mul_of_dvd_right (ih h) _

/-- The constant term is one. Every other term is divisible by r.
At r equal to one the first two terms could cancel. -/
lemma signed_ne {T : Finset ℕ} (h0 : 0 ∈ T) {r : ℕ} (hr : r ≠ 1) :
    ∑ i ∈ T, (-1 : ℤ)^i * (r.descFactorial i : ℤ) ≠ 0 := by
  have hd : (r : ℤ) ∣ ∑ i ∈ T.erase 0, (-1 : ℤ)^i * (r.descFactorial i : ℤ) :=
    dvd_sum fun i hi => dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (desc_dvd r i (mem_erase.mp hi).1)) _
  intro he
  have he' := add_sum_erase T (fun i => (-1 : ℤ)^i * (r.descFactorial i : ℤ)) h0
  rw [he] at he'
  simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul] at he'
  have hd1 : (r : ℤ) ∣ 1 := (dvd_add_left hd).mp (he'.symm ▸ dvd_zero (r : ℤ))
  exact hr (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd1)))

lemma signed_bound (T : Finset ℕ) (r : ℕ) :
    (∑ i ∈ T, (-1 : ℤ)^i * (r.descFactorial i : ℤ)).natAbs ≤ (r+1).factorial := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]
  let U := T.filter (fun i => i ≤ r)
  have hU : U ⊆ range (r+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have he : ∑ i ∈ U, r.descFactorial i = ∑ i ∈ T, r.descFactorial i := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    exact Nat.descFactorial_eq_zero_iff_lt.mpr
      (lt_of_not_ge fun e => h (mem_filter.mpr ⟨hi, e⟩))
  rw [← he]
  calc
    _ ≤ ∑ i ∈ range (r+1), r.descFactorial i := sum_le_sum_of_subset hU
    _ ≤ ∑ _i ∈ range (r+1), r.factorial := sum_le_sum (fun i _ => desc_bound r i)
    _ = (r+1).factorial := by rw [sum_const, card_range, smul_eq_mul, Nat.factorial_succ]

lemma shift_obstruction {T : Finset ℕ} {n p r m : ℕ} (h0 : 0 ∈ T)
    (he : n.factorial * (∑ i ∈ T, (n+1).ascFactorial i) = m^2)
    (hp : Odd (n.factorial.factorization p)) (hpr : p ∣ n+1+r) (hr : r ≠ 1) :
    p ≤ (r+1).factorial := by
  have hd := Int.natCast_dvd_natCast.mpr (odd_forces he hp)
  rw [Nat.cast_sum] at hd
  have hd' := (Int.ModEq.sum (fun i (_ : i ∈ T) => shift_mod hpr i)).dvd_iff.mp hd
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (signed_ne h0 hr))
    (Int.natCast_dvd.mp hd')).trans (signed_bound T r)


lemma shifted_digits {S : Finset ℕ} {n : ℕ} (hn : n ∈ S) (hmin : ∀ i ∈ S, n ≤ i) :
    ∃ T : Finset ℕ, 0 ∈ T ∧
      n.factorial * (∑ i ∈ T, (n+1).ascFactorial i) = ∑ i ∈ S, i.factorial := by
  refine ⟨S.image (fun i => i - n), mem_image.mpr ⟨n, hn, Nat.sub_self _⟩, ?_⟩
  rw [Finset.mul_sum, sum_image]
  · exact sum_congr rfl fun i hi => by
      rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le (hmin i hi)]
  · intro i hi j hj hij
    dsimp only at hij
    have := hmin i hi
    have := hmin j hj
    omega

/-- A necessary condition on the minimum digit alone.
For instance a shift r of two rules out divisors above six
with odd valuation in the first factorial. -/
lemma necessary_shift {S : Finset ℕ} {n m : ℕ} (hn : n ∈ S) (hmin : ∀ i ∈ S, n ≤ i)
    (hs : (∑ i ∈ S, i.factorial) = m^2) :
    ∀ p r : ℕ, Odd (n.factorial.factorization p) → p ∣ n+1+r → r ≠ 1 →
      p ≤ (r+1).factorial := by
  obtain ⟨T, hT, he⟩ := shifted_digits hn hmin
  intro p r hp hpr hr
  exact shift_obstruction hT (he.trans hs) hp hpr hr

lemma residue_prefix {S : Finset ℕ} {n m : ℕ} (hn : n ∈ S) (hmin : ∀ i ∈ S, n ≤ i)
    (hs : (∑ i ∈ S, i.factorial) = m^2) (t : ℕ) (ht : n < t) :
    ∃ U ∈ (Ioo n t).powerset, m^2 ≡ n.factorial + ∑ i ∈ U, i.factorial [MOD t.factorial] := by
  let B := S.filter (fun i => i < t)
  have hB : n ∈ B := mem_filter.mpr ⟨hn, ht⟩
  refine ⟨B.erase n, mem_powerset.mpr ?_, ?_⟩
  · intro i hi
    obtain ⟨hne, hb⟩ := mem_erase.mp hi
    obtain ⟨his, hit⟩ := mem_filter.mp hb
    exact mem_Ioo.mpr ⟨lt_of_le_of_ne (hmin i his) (Ne.symm hne), hit⟩
  · have dec : (∑ i ∈ B, i.factorial) +
        (∑ i ∈ S with ¬i < t, i.factorial) = ∑ i ∈ S, i.factorial :=
      sum_filter_add_sum_filter_not S (fun i => i < t) Nat.factorial
    have hdiv : t.factorial ∣ ∑ i ∈ S with ¬i < t, i.factorial :=
      dvd_sum fun i hi => Nat.factorial_dvd_factorial (le_of_not_gt (mem_filter.mp hi).2)
    rw [add_sum_erase B Nat.factorial hB, ← hs, ← dec]
    change _ % _ = _ % _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero, Nat.mod_mod]

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1.H1 := by
  rintro ⟨C, hc⟩ ⟨B, hb⟩
  let N := 48*C + 3*B + 24
  refine (Set.finite_Iic (2*N.factorial)).subset ?_
  rintro a ⟨⟨S, _hpos, ha⟩, m, hm⟩
  have hs : (∑ i ∈ S, i.factorial) = m^2 := ha.symm.trans hm.symm
  change a ≤ 2*N.factorial
  rw [ha]
  by_cases hbd : ∀ i ∈ S, i ≤ N
  · exact lowBound hbd
  push Not at hbd
  obtain ⟨i, hi, hni⟩ := hbd
  have hne : S.Nonempty := ⟨i, hi⟩
  let b := S.min' hne
  let n := S.max' hne
  have hmin : b ∈ S := S.min'_mem _
  have hmax : n ∈ S := S.max'_mem _
  have lo : ∀ j ∈ S, b ≤ j := fun j hj => S.min'_le _ hj
  have up : ∀ j ∈ S, j ≤ n := fun j hj => S.le_max' _ hj
  have hn : 48*C + 3*B + 24 < n := lt_of_lt_of_le hni (up i hi)
  exfalso
  by_cases hlarge : B ≤ b
  · obtain ⟨t, ht, _, hf⟩ := hb b hlarge (necessary_shift hmin lo hs)
    obtain ⟨U, hu, he⟩ := residue_prefix hmin lo hs t ht
    exact hf U hu (m % t.factorial) (mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _)))
      (((Nat.mod_modEq _ _).pow 2).trans he)
  · obtain ⟨T, ht, hlow, hhigh, _⟩ := cut_sandwich hmax up (k := n/2) (by omega)
    let A := n.factorial + ∑ i ∈ T, i.factorial
    change A ≤ _ at hlow
    change _ ≤ A + _ at hhigh
    rw [hs] at hlow hhigh
    have hroot := square_window (n := n) (k := n/2) (a := A) (by omega)
      (Nat.le_add_right _ _) hlow hhigh
    have hw := four_weights (C := C) (n := n) (by omega) hmin (by omega)
    rw [hs] at hw
    specialize hc n (by omega)
    have hsingle := (single_le_sum (f := fun T : Finset ℕ =>
        let a := n.factorial + ∑ i ∈ T, i.factorial
        let x := ((a-1).sqrt+1)^2
        if x ≤ a + 2*(n/2).factorial then
          ∏ j ∈ range 4, let f := (n/3+j+1).factorial; min (n/3-1) (f / (x % f))
        else 0) (fun _ _ => Nat.zero_le _) ht).trans hc
    dsimp only at hsingle
    change (if ((A-1).sqrt+1)^2 ≤ A + 2*(n/2).factorial then _ else _) ≤ _ at hsingle
    rw [hroot, if_pos hhigh] at hsingle
    exact (not_le_of_gt hw) hsingle

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R3

