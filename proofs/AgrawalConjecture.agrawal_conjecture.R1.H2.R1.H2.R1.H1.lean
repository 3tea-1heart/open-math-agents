import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H2_R1

-- Step AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H2.R1
-- Credit: @benfavre

namespace AgrawalH1Proof

open Polynomial Finset

private def cycMul (n d : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range d).map fun j =>
    ((List.range d).foldl
      (fun acc i => acc + a.getD i 0 * b.getD ((j + d - i) % d) 0) 0) % n

private def cycOne (d : ℕ) : List ℕ :=
  1 :: List.replicate (d - 1) 0

private def cycXSub1 (n d : ℕ) : List ℕ :=
  (n - 1) :: 1 :: List.replicate (d - 2) 0

private def cycPowFuel (n d : ℕ) (base : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => cycOne d
  | fuel + 1, e =>
    if e = 0 then cycOne d
    else
      let half := cycPowFuel n d base fuel (e / 2)
      let sq := cycMul n d half half
      if e % 2 = 0 then sq else cycMul n d sq base

private def failsAt (n d : ℕ) : Bool :=
  let v := cycPowFuel n d (cycXSub1 n d) 9 n
  (List.range d).any fun j =>
    (v.getD j 0 + (if j = 0 then 1 else 0) + (if j = n % d then n - 1 else 0)) % n != 0

private def isComp300 (n : ℕ) : Bool :=
  4 ≤ n && ([2, 3, 5, 7, 11, 13, 17] : List ℕ).any fun q => q < n && n % q == 0

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all fun k =>
    let n := lo + k
    if !isComp300 n then true
    else
      ([(3, 9), (5, 5), (7, 7), (11, 11)] : List (ℕ × ℕ)).all fun pd =>
        if 2 * pd.1 * pd.1 < n && Nat.gcd n pd.1 == 1 then failsAt n pd.2 else true

set_option maxRecDepth 4096 in
private theorem checkRange_0 : checkRange 0 101 = true := by decide

set_option maxRecDepth 4096 in
private theorem checkRange_1 : checkRange 101 100 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkRange_2a : checkRange 201 50 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkRange_2b : checkRange 251 50 = true := by decide

private theorem isComp300_of_composite {n : ℕ} (hn : n ≤ 300) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    isComp300 n = true := by
  have h4 : 4 ≤ n := by
    by_contra hlt
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl <;> exact hnp (by decide)
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hqlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => hnp (heq ▸ hq)
  have hqsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq17 : n.minFac ≤ 17 := by
    by_contra hgt
    have : 18 ≤ n.minFac := by omega
    have : 18 * 18 ≤ n.minFac * n.minFac := Nat.mul_le_mul this this
    omega
  have hmem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
    have h2 : 2 ≤ n.minFac := hq.two_le
    interval_cases h : n.minFac <;> first | decide | exact absurd hq (by decide)
  unfold isComp300
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  exact ⟨h4, n.minFac, hmem, hqlt, Nat.mod_eq_zero_of_dvd hqdvd⟩

private theorem failsAt_of_small {n p d : ℕ} (hn : n ≤ 300) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hpd : (p, d) ∈ ([(3, 9), (5, 5), (7, 7), (11, 11)] : List (ℕ × ℕ)))
    (h2p : 2 * p * p < n) (hcop : n.Coprime p) : failsAt n d = true := by
  have hcomp : isComp300 n = true := isComp300_of_composite hn h1 hnp
  have hchk : ∀ lo len, checkRange lo len = true → lo ≤ n → n < lo + len → failsAt n d = true := by
    intro lo len hcr hlo hhi
    unfold checkRange at hcr
    rw [List.all_eq_true] at hcr
    have hk := hcr (n - lo) (List.mem_range.mpr (by omega))
    dsimp only at hk
    have hadd : lo + (n - lo) = n := by omega
    rw [hadd, hcomp] at hk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hk
    have hpd' := hk (p, d) hpd
    have hcond : (2 * p * p < n && (Nat.gcd n p == 1)) = true := by
      simp [h2p, Nat.Coprime.gcd_eq_one hcop]
    simpa [hcond] using hpd'
  by_cases h100 : n < 101
  · exact hchk 0 101 checkRange_0 (by omega) (by omega)
  · by_cases h200 : n < 201
    · exact hchk 101 100 checkRange_1 (by omega) (by omega)
    · by_cases h250 : n < 251
      · exact hchk 201 50 checkRange_2a (by omega) (by omega)
      · exact hchk 251 50 checkRange_2b (by omega) (by omega)

private theorem not_dvd_descFactorial {n q m : ℕ} (hn : 0 < n) (hq : q.Prime) (hdvd : q ∣ n)
    (hm : m < q) : ¬ q ∣ (n - 1).descFactorial m := by
  induction m with
  | zero =>
    simp only [Nat.descFactorial_zero]
    exact fun h => hq.not_dvd_one h
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    intro h
    rcases hq.dvd_mul.mp h with h1 | h2
    · have hqn : q ≤ n := Nat.le_of_dvd hn hdvd
      have hsub : (n - 1 - k) + (k + 1) = n := by omega
      have hdk : q ∣ k + 1 := (Nat.dvd_add_right h1).mp (hsub.symm ▸ hdvd)
      exact absurd (Nat.le_of_dvd (by omega) hdk) (by omega)
    · exact ih (by omega) h2

private theorem mul_descFactorial_pred (n k : ℕ) :
    n * (n - 1).descFactorial k = n.descFactorial (k + 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← ih]
    have : n - 1 - j = n - (j + 1) := by omega
    rw [this]; ring

private theorem not_dvd_choose_minFac {n : ℕ} (h1 : 1 < n) (_hnp : ¬ n.Prime) :
    ¬ n ∣ n.choose n.minFac := by
  set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ n := Nat.minFac_dvd n
  have hqpos : 0 < q := hq.pos
  intro hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hdesc : n * (n - 1).descFactorial (q - 1) = q.factorial * n.choose q := by
    rw [mul_descFactorial_pred, show q - 1 + 1 = q by omega, Nat.descFactorial_eq_factorial_mul_choose]
  have hcancel : (n - 1).descFactorial (q - 1) = q.factorial * t := by
    have : n * (n - 1).descFactorial (q - 1) = n * (q.factorial * t) := by
      rw [hdesc, ht]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hqdvd_df : q ∣ (n - 1).descFactorial (q - 1) := by
    rw [hcancel]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial hqpos le_rfl) t
  exact not_dvd_descFactorial (by omega) hq hqdvd (by omega) hqdvd_df

private theorem poly_ne_zero {n : ℕ} (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqlt : q < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => hnp (heq ▸ hq)
  have hq2 : 2 ≤ q := hq.two_le
  intro hzero
  have hc := congrArg (fun P : Polynomial (ZMod n) => P.coeff q) hzero
  simp only [coeff_zero, coeff_sub, coeff_X_pow, coeff_one] at hc
  have h1' : (if q = n then (1 : ZMod n) else 0) = 0 := if_neg (by omega)
  have h2' : (if q = 0 then (1 : ZMod n) else 0) = 0 := if_neg (by omega)
  rw [h1', h2', sub_zero, sub_zero] at hc
  have hbin : (((X : Polynomial (ZMod n)) - 1) ^ n).coeff q =
      (-1 : ZMod n) ^ (n - q) * (n.choose q : ZMod n) := by
    rw [sub_eq_add_neg, add_pow, finsetSum_coeff]
    have hterm : ∀ b ∈ Finset.range (n + 1),
        ((X : Polynomial (ZMod n)) ^ b * (-1 : Polynomial (ZMod n)) ^ (n - b) * (n.choose b : Polynomial (ZMod n))).coeff q =
        if b = q then (-1 : ZMod n) ^ (n - b) * (n.choose b : ZMod n) else 0 := by
      intro b _
      have heq : (X : Polynomial (ZMod n)) ^ b * (-1 : Polynomial (ZMod n)) ^ (n - b) * (n.choose b : Polynomial (ZMod n)) =
          C ((-1 : ZMod n) ^ (n - b) * (n.choose b : ZMod n)) * (X : Polynomial (ZMod n)) ^ b := by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
      rw [heq, coeff_C_mul_X_pow]
      by_cases hbq : b = q
      · subst hbq; simp
      · simp [hbq, Ne.symm hbq]
    rw [Finset.sum_congr rfl hterm]
    simp [show q ∈ Finset.range (n + 1) from Finset.mem_range.mpr (by omega)]
  rw [hbin] at hc
  have hcz : (n.choose q : ZMod n) = 0 := by
    have hunit : (-1 : ZMod n) ^ (n - q) * ((-1 : ZMod n) ^ (n - q) * (n.choose q : ZMod n)) = 0 := by
      rw [hc, mul_zero]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hunit
    simpa using hunit
  exact not_dvd_choose_minFac h1 hnp ((ZMod.natCast_eq_zero_iff (n.choose q) n).mp hcz)

private theorem X_pow_sub_one_dvd_of_dvd {R : Type*} [CommRing R] {a b : ℕ} (h : a ∣ b) :
    ((X : Polynomial R) ^ a - 1) ∣ ((X : Polynomial R) ^ b - 1) := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow ((X : Polynomial R) ^ a) 1 k

private theorem X_pow_sub_one_dvd_mod {R : Type*} [CommRing R] (d k : ℕ) (_hd : 0 < d) :
    ((X : Polynomial R) ^ d - 1) ∣ ((X : Polynomial R) ^ k - (X : Polynomial R) ^ (k % d)) := by
  have hk : (X : Polynomial R) ^ k = (X : Polynomial R) ^ (k % d) * (X : Polynomial R) ^ (d * (k / d)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hk]
  have : (X : Polynomial R) ^ (k % d) * (X : Polynomial R) ^ (d * (k / d)) -
      (X : Polynomial R) ^ (k % d) =
      (X : Polynomial R) ^ (k % d) * ((X : Polynomial R) ^ (d * (k / d)) - 1) := by ring
  rw [this]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_of_dvd (dvd_mul_right d (k / d))) _

private noncomputable def evalPoly (n d : ℕ) (v : List ℕ) : Polynomial (ZMod n) :=
  ∑ i ∈ Finset.range d, C (v.getD i 0 : ZMod n) * X ^ i

private theorem list_range_sum (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private theorem foldl_add_eq_sum (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc i => acc + f i) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem evalPoly_cycMul (n d : ℕ) (hd : 0 < d) (a b : List ℕ) :
    ((X : Polynomial (ZMod n)) ^ d - 1) ∣
      evalPoly n d (cycMul n d a b) - evalPoly n d a * evalPoly n d b := by
  have hmul : evalPoly n d a * evalPoly n d b =
      ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range d,
        C ((a.getD i 0 * b.getD k 0 : ℕ) : ZMod n) * X ^ (i + k) := by
    unfold evalPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_mul, pow_add, mul_assoc, mul_left_comm, mul_comm]
  have hred : ((X : Polynomial (ZMod n)) ^ d - 1) ∣
      (∑ i ∈ Finset.range d, ∑ k ∈ Finset.range d,
        C ((a.getD i 0 * b.getD k 0 : ℕ) : ZMod n) * X ^ (i + k)) -
      (∑ i ∈ Finset.range d, ∑ k ∈ Finset.range d,
        C ((a.getD i 0 * b.getD k 0 : ℕ) : ZMod n) * X ^ ((i + k) % d)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_mod d (i + k) hd) _
  have heq : evalPoly n d (cycMul n d a b) =
      ∑ i ∈ Finset.range d, ∑ k ∈ Finset.range d,
        C ((a.getD i 0 * b.getD k 0 : ℕ) : ZMod n) * X ^ ((i + k) % d) := by
    unfold evalPoly cycMul
    have hLHS : ∑ j ∈ Finset.range d,
        C ((((List.range d).map fun j =>
          ((List.range d).foldl
            (fun acc i => acc + a.getD i 0 * b.getD ((j + d - i) % d) 0) 0) % n).getD j 0 : ℕ) : ZMod n) * X ^ j =
        ∑ j ∈ Finset.range d, ∑ i ∈ Finset.range d,
          C ((a.getD i 0 * b.getD ((j + d - i) % d) 0 : ℕ) : ZMod n) * X ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < d := Finset.mem_range.mp hj
      have hget : ((List.range d).map fun j =>
          ((List.range d).foldl
            (fun acc i => acc + a.getD i 0 * b.getD ((j + d - i) % d) 0) 0) % n).getD j 0 =
          ((List.range d).foldl
            (fun acc i => acc + a.getD i 0 * b.getD ((j + d - i) % d) 0) 0) % n := by
        rw [List.getD_eq_getElem _ _ (by simp [hjlt]), List.getElem_map, List.getElem_range]
      rw [hget, ZMod.natCast_mod, foldl_add_eq_sum, zero_add]
      have hsum : (((List.range d).map fun i => a.getD i 0 * b.getD ((j + d - i) % d) 0).sum : ℕ) =
          ∑ i ∈ Finset.range d, a.getD i 0 * b.getD ((j + d - i) % d) 0 :=
        list_range_sum d _
      rw [hsum, Nat.cast_sum, map_sum, Finset.sum_mul]
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < d := Finset.mem_range.mp hi
    refine Finset.sum_bij (fun j _ => (j + d - i) % d) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
    · intro j1 hj1 j2 hj2 heq'
      have hj1' : j1 < d := Finset.mem_range.mp hj1
      have hj2' : j2 < d := Finset.mem_range.mp hj2
      have h1 : (i + (j1 + d - i) % d) % d = j1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i + (j1 + d - i) = j1 + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj1']
      have h2 : (i + (j2 + d - i) % d) % d = j2 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i + (j2 + d - i) = j2 + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj2']
      rw [← h1, heq', h2]
    · intro k hk
      have hk' : k < d := Finset.mem_range.mp hk
      refine ⟨(i + k) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
      by_cases hik : i + k < d
      · rw [Nat.mod_eq_of_lt hik]
        have : i + k + d - i = k + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk']
      · have hmod : (i + k) % d = i + k - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : i + k - d + d - i = k := by omega
        rw [this, Nat.mod_eq_of_lt hk']
    · intro j hj
      have hj' : j < d := Finset.mem_range.mp hj
      congr 2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i + (j + d - i) = j + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
  rw [hmul, heq]
  have := dvd_neg.mpr hred
  simpa [neg_sub] using this

private theorem evalPoly_cycOne (n d : ℕ) (hd : 0 < d) :
    evalPoly n d (cycOne d) = 1 := by
  unfold evalPoly cycOne
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hilt : i < d := Finset.mem_range.mp hi
    cases i with
    | zero => exact absurd rfl hi0
    | succ k =>
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      simp
  · intro h0
    exact absurd (Finset.mem_range.mpr hd) h0

private theorem evalPoly_cycXSub1 (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    evalPoly n d (cycXSub1 n d) = (X : Polynomial (ZMod n)) - 1 := by
  have : NeZero n := ⟨by omega⟩
  unfold evalPoly cycXSub1
  have hsum : ∑ i ∈ Finset.range d, C (((n - 1) :: 1 :: List.replicate (d - 2) 0).getD i 0 : ZMod n) * X ^ i =
      C ((n - 1 : ℕ) : ZMod n) * X ^ 0 + C ((1 : ℕ) : ZMod n) * X ^ 1 := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide)]
      simp
    · intro i hi hni
      have hilt : i < d := Finset.mem_range.mp hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      match i with
      | 0 => exact absurd rfl hni.1
      | 1 => exact absurd rfl hni.2
      | k + 2 =>
        rw [List.getD_cons_succ, List.getD_cons_succ,
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
        simp
  rw [hsum]
  have hneg1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
    have : ((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, show n - 1 + 1 = n by omega, ZMod.natCast_self]
    simpa using eq_neg_of_add_eq_zero_left this
  rw [hneg1]
  simp [sub_eq_add_neg, add_comm]

private theorem evalPoly_cycPowFuel (n d : ℕ) (hd : 0 < d) (base : List ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel →
      ((X : Polynomial (ZMod n)) ^ d - 1) ∣
        evalPoly n d (cycPowFuel n d base fuel e) - (evalPoly n d base) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [cycPowFuel, evalPoly_cycOne n d hd]
  | succ fuel ih =>
    intro e he
    unfold cycPowFuel
    by_cases he0 : e = 0
    · simp [he0, evalPoly_cycOne n d hd]
    · simp only [he0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hIH := ih (e / 2) hhalf
      set H := evalPoly n d (cycPowFuel n d base fuel (e / 2))
      set B := evalPoly n d base
      set M : Polynomial (ZMod n) := X ^ d - 1
      have hsq1 : M ∣ H * H - B ^ (e / 2) * B ^ (e / 2) := by
        have : H * H - B ^ (e / 2) * B ^ (e / 2) = (H - B ^ (e / 2)) * (H + B ^ (e / 2)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hIH _
      have hsq2 : M ∣ evalPoly n d (cycMul n d (cycPowFuel n d base fuel (e / 2))
          (cycPowFuel n d base fuel (e / 2))) - H * H := evalPoly_cycMul n d hd _ _
      have hsq : M ∣ evalPoly n d (cycMul n d (cycPowFuel n d base fuel (e / 2))
          (cycPowFuel n d base fuel (e / 2))) - B ^ (2 * (e / 2)) := by
        have h := dvd_add hsq2 hsq1
        have hpow : B ^ (e / 2) * B ^ (e / 2) = B ^ (2 * (e / 2)) := by
          rw [← pow_add, two_mul]
        rw [hpow] at h
        simpa [sub_add_sub_cancel] using h
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        have : 2 * (e / 2) = e := by omega
        rwa [this] at hsq
      · simp only [hev, ↓reduceIte]
        set S := cycMul n d (cycPowFuel n d base fuel (e / 2)) (cycPowFuel n d base fuel (e / 2))
        have hmul1 : M ∣ evalPoly n d (cycMul n d S base) - evalPoly n d S * B :=
          evalPoly_cycMul n d hd S base
        have hmul2 : M ∣ evalPoly n d S * B - B ^ (2 * (e / 2)) * B := by
          rw [← sub_mul]
          exact dvd_mul_of_dvd_left hsq B
        have hcomb := dvd_add hmul1 hmul2
        have hpow : B ^ (2 * (e / 2)) * B = B ^ e := by
          rw [← pow_succ, show 2 * (e / 2) + 1 = e by omega]
        rw [hpow] at hcomb
        simpa [sub_add_sub_cancel] using hcomb

private theorem not_dvd_of_failsAt {n d : ℕ} (hn1 : 1 < n) (hn300 : n ≤ 300) (hd : 2 ≤ d)
    (hf : failsAt n d = true) :
    ¬ (((X : Polynomial (ZMod n)) ^ d - 1) ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  intro hdvd
  set v := cycPowFuel n d (cycXSub1 n d) 9 n
  have hd0 : 0 < d := by omega
  have hpow : ((X : Polynomial (ZMod n)) ^ d - 1) ∣
      evalPoly n d v - ((X : Polynomial (ZMod n)) - 1) ^ n := by
    have h := evalPoly_cycPowFuel n d hd0 (cycXSub1 n d) 9 n (by omega)
    rwa [evalPoly_cycXSub1 n d (by omega) hd] at h
  have hmod : ((X : Polynomial (ZMod n)) ^ d - 1) ∣
      (X : Polynomial (ZMod n)) ^ n - (X : Polynomial (ZMod n)) ^ (n % d) :=
    X_pow_sub_one_dvd_mod d n hd0
  set Q : Polynomial (ZMod n) := evalPoly n d v - ((X : Polynomial (ZMod n)) ^ (n % d) - 1)
  have hQ_dvd : ((X : Polynomial (ZMod n)) ^ d - 1) ∣ Q := by
    have h1 := dvd_add hpow hdvd
    have h2 := dvd_add h1 hmod
    have hEq : evalPoly n d v - ((X : Polynomial (ZMod n)) - 1) ^ n +
        (((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)) +
        ((X : Polynomial (ZMod n)) ^ n - (X : Polynomial (ZMod n)) ^ (n % d)) = Q := by
      dsimp [Q]; ring
    rwa [hEq] at h2
  have hQ_zero : Q = 0 := by
    obtain ⟨R, hR⟩ := hQ_dvd
    by_contra hQne
    have hRne : R ≠ 0 := by
      rintro rfl; simp at hR; exact hQne hR
    have hmon : ((X : Polynomial (ZMod n)) ^ d - 1).Monic := monic_X_pow_sub_C 1 (by omega)
    have hdegM : ((X : Polynomial (ZMod n)) ^ d - 1).natDegree = d := natDegree_X_pow_sub_C
    have hdegQ : d ≤ Q.natDegree := by
      rw [hR, hmon.natDegree_mul' hRne, hdegM]
      omega
    have hQlt : Q.natDegree < d := by
      have h1 : (evalPoly n d v).natDegree < d := by
        have hle : (evalPoly n d v).natDegree ≤ d - 1 := by
          refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hilt : i < d := Finset.mem_range.mp hi
          exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
        omega
      have h2 : ((X : Polynomial (ZMod n)) ^ (n % d) - 1).natDegree < d := by
        have hlt : n % d < d := Nat.mod_lt n hd0
        exact lt_of_le_of_lt (natDegree_sub_le _ _) (by
          simp only [natDegree_X_pow, natDegree_one, max_lt_iff]
          exact ⟨hlt, hd0⟩)
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt h1 h2)
    omega
  unfold failsAt at hf
  rw [List.any_eq_true] at hf
  obtain ⟨j, hjmem, hjne⟩ := hf
  have hjlt : j < d := List.mem_range.mp hjmem
  have hcoeff := congrArg (fun P : Polynomial (ZMod n) => P.coeff j) hQ_zero
  simp only [coeff_zero, Q, coeff_sub, coeff_X_pow, coeff_one] at hcoeff
  have hev : (evalPoly n d v).coeff j = (v.getD j 0 : ZMod n) := by
    unfold evalPoly
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp [coeff_X_pow]
    · intro i _ hij
      simp [coeff_X_pow, hij.symm]
    · intro hjnot
      exact absurd (Finset.mem_range.mpr hjlt) hjnot
  rw [hev] at hcoeff
  have hneg1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
    have : ((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, show n - 1 + 1 = n by omega, ZMod.natCast_self]
    simpa using eq_neg_of_add_eq_zero_left this
  have hcast : ((v.getD j 0 + (if j = 0 then 1 else 0) + (if j = n % d then n - 1 else 0) : ℕ) : ZMod n) = 0 := by
    push_cast
    by_cases h0 : j = 0 <;> by_cases hm : j = n % d
    · rw [if_pos h0, if_pos hm] at hcoeff ⊢; simp [hneg1] at hcoeff ⊢; linear_combination hcoeff
    · rw [if_pos h0, if_neg hm] at hcoeff ⊢; simp at hcoeff ⊢; linear_combination hcoeff
    · rw [if_neg h0, if_pos hm] at hcoeff ⊢; simp [hneg1] at hcoeff ⊢; linear_combination hcoeff
    · rw [if_neg h0, if_neg hm] at hcoeff ⊢; simp at hcoeff ⊢; linear_combination hcoeff
  have hmod0 : (v.getD j 0 + (if j = 0 then 1 else 0) + (if j = n % d then n - 1 else 0)) % n = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ n).mp hcast)
  simp only [bne_iff_ne, ne_eq] at hjne
  exact hjne hmod0

private theorem deg_lt_n (n : ℕ) (h1 : 1 < n) :
    (((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)).natDegree < n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  set P : Polynomial (ZMod n) := ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)
  by_cases hP0 : P = 0
  · rw [hP0, natDegree_zero]; omega
  · have hle : P.natDegree ≤ n := by
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · have hmon1 : ((X : Polynomial (ZMod n)) - 1).Monic := monic_X_sub_C 1
        have hdeg1 : ((X : Polynomial (ZMod n)) - 1).natDegree = 1 := natDegree_X_sub_C 1
        rw [hmon1.natDegree_pow n, hdeg1, mul_one]
      · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact natDegree_X_pow_le n
        · simp
    refine lt_of_le_of_ne hle fun heq => ?_
    have hlc : P.coeff n = 0 := by
      dsimp [P]
      simp only [coeff_sub, coeff_X_pow, ↓reduceIte, coeff_one]
      have h0 : (if n = 0 then (1 : ZMod n) else 0) = 0 := if_neg (by omega)
      rw [h0, sub_zero]
      have hmon1 : ((X : Polynomial (ZMod n)) - 1).Monic := monic_X_sub_C 1
      have hmon : (((X : Polynomial (ZMod n)) - 1) ^ n).Monic := hmon1.pow n
      have hdeg : (((X : Polynomial (ZMod n)) - 1) ^ n).natDegree = n := by
        rw [hmon1.natDegree_pow n, show ((X : Polynomial (ZMod n)) - 1).natDegree = 1 from natDegree_X_sub_C 1, mul_one]
      have hcoeffn : (((X : Polynomial (ZMod n)) - 1) ^ n).coeff n = 1 := by
        calc (((X : Polynomial (ZMod n)) - 1) ^ n).coeff n
            = (((X : Polynomial (ZMod n)) - 1) ^ n).coeff (((X : Polynomial (ZMod n)) - 1) ^ n).natDegree := by
                rw [hdeg]
          _ = 1 := hmon.leadingCoeff
      rw [hcoeffn, sub_self]
    have hne : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    rw [heq] at hne
    exact hne hlc

theorem agrawal_false_le_300 (n p k : ℕ) (hn : n ≤ 300) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hcop : n.Coprime p) (hk : 0 < k)
    (hdvd : ((X : Polynomial (ZMod n)) ^ (p ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)) : False := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  set r := p ^ (k + 1)
  have hrpos : 0 < r := pow_pos hp.pos _
  have hpp_le_r : p * p ≤ r := by
    have : p ^ 2 ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    simpa [sq] using this
  by_cases hbig : n ≤ 2 * r
  · obtain ⟨Q, hQ⟩ := hdvd
    have hPne := poly_ne_zero h1 hnp
    have hQne : Q ≠ 0 := by
      rintro rfl; simp at hQ; exact hPne hQ
    have hmon1 : ((X : Polynomial (ZMod n)) ^ r - 1).Monic := monic_X_pow_sub_C 1 hrpos.ne'
    have hmon : (((X : Polynomial (ZMod n)) ^ r - 1) ^ 2).Monic := hmon1.pow 2
    have hdegM : (((X : Polynomial (ZMod n)) ^ r - 1) ^ 2).natDegree = 2 * r := by
      rw [hmon1.natDegree_pow 2]
      congr 1
      exact natDegree_X_pow_sub_C
    have hdegP : 2 * r ≤ (((X : Polynomial (ZMod n)) - 1) ^ n -
        ((X : Polynomial (ZMod n)) ^ n - 1)).natDegree := by
      rw [hQ, hmon.natDegree_mul' hQne, hdegM]
      omega
    have hlt := deg_lt_n n h1
    omega
  · have h2pp : 2 * p * p < n := by
      nlinarith
    have hp12 : p ≤ 12 := by
      by_contra hgt
      have : 13 ≤ p := by omega
      nlinarith
    have hp11 : p ≤ 11 := by
      by_contra hgt
      have hp12eq : p = 12 := by omega
      subst hp12eq
      exact absurd hp (by decide)
    have hdvd1 : ((X : Polynomial (ZMod n)) ^ r - 1) ∣
        ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) :=
      dvd_trans (dvd_pow_self _ (by decide)) hdvd
    have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    rcases hcases with rfl | rfl | rfl | rfl
    · have h9dvd : 9 ∣ r := by
        have : 3 ^ 2 ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
        simpa using this
      have hxdvd := dvd_trans (X_pow_sub_one_dvd_of_dvd h9dvd) hdvd1
      have hf := failsAt_of_small hn h1 hnp (by decide : (3, 9) ∈ [(3, 9), (5, 5), (7, 7), (11, 11)]) h2pp hcop
      exact not_dvd_of_failsAt h1 hn (by decide) hf hxdvd
    · have h5dvd : 5 ∣ r := dvd_pow_self 5 (by omega)
      have hxdvd := dvd_trans (X_pow_sub_one_dvd_of_dvd h5dvd) hdvd1
      have hf := failsAt_of_small hn h1 hnp (by decide : (5, 5) ∈ [(3, 9), (5, 5), (7, 7), (11, 11)]) h2pp hcop
      exact not_dvd_of_failsAt h1 hn (by decide) hf hxdvd
    · have h7dvd : 7 ∣ r := dvd_pow_self 7 (by omega)
      have hxdvd := dvd_trans (X_pow_sub_one_dvd_of_dvd h7dvd) hdvd1
      have hf := failsAt_of_small hn h1 hnp (by decide : (7, 7) ∈ [(3, 9), (5, 5), (7, 7), (11, 11)]) h2pp hcop
      exact not_dvd_of_failsAt h1 hn (by decide) hf hxdvd
    · have h11dvd : 11 ∣ r := dvd_pow_self 11 (by omega)
      have hxdvd := dvd_trans (X_pow_sub_one_dvd_of_dvd h11dvd) hdvd1
      have hf := failsAt_of_small hn h1 hnp (by decide : (11, 11) ∈ [(3, 9), (5, 5), (7, 7), (11, 11)]) h2pp hcop
      exact not_dvd_of_failsAt h1 hn (by decide) hf hxdvd

end AgrawalH1Proof

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n p k hn h1 hnp hp hp3 hcop hk _ hdvd _
  exact (AgrawalH1Proof.agrawal_false_le_300 n p k hn h1 hnp hp hp3 hcop hk hdvd).elim
