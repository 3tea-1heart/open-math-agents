import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1_H2_R1

/-
Step Grimm.grimm_conjecture.R2.H2.R1.H2.R1.H1:
For every n with 8 <= n <= 300 and every composite run [n, n + k), since 307 is prime we have
n + k <= 307. An explicit 307-entry witness table wTable assigns to each composite m in [8, 306]
a prime divisor wTable[m] | m that is injective on every prime-free interval below 307 (verified
against the next-prime table nextPTable with gap <= 14). Hence for every subset T of Fin k,
T.card <= (T.biUnion (fun i => (n + i.val).primeFactors)).card, ruling out card + 1 = T.card.
-/

namespace GrimmSmall300

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDivFrom n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 20

private lemma noDivFrom_spec :
    ∀ (fuel n d : ℕ), noDivFrom n d fuel = true →
      ∀ m : ℕ, d ≤ m → m < d + fuel → m * m ≤ n → ¬ m ∣ n
  | 0, _, _, _, _, h1, h2, _ => by omega
  | fuel + 1, n, d, h, m, hdm, hmf, hsq => by
    unfold noDivFrom at h
    split_ifs at h with hgt hmod
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hEq : m = d
      · subst hEq
        intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivFrom_spec fuel n (d + 1) h m (by omega) (by omega) hsq

private lemma prime_of_isPrimeB {n : ℕ} (hn : n ≤ 400) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have h2m : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) (fun hp => hne hp.minFac_eq)
  have hmlt : n.minFac < 22 := by nlinarith
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  exact noDivFrom_spec 20 n 2 hnd n.minFac h2m (by omega) hsq hdvd

private def wTable : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 5, 0, 3, 0, 7, 5, 2, 0, 3, 0, 5, 7, 11, 0, 2, 5, 13, 3, 7, 0, 5, 0, 2, 11, 17, 7, 3, 0, 19, 13, 5, 0, 7, 0, 11, 5, 23, 0, 3, 7, 5, 17, 13, 0, 3, 11, 7, 19, 29, 0, 5, 0, 31, 7, 2, 13, 11, 0, 17, 23, 7, 0, 3, 0, 37, 5, 19, 11, 13, 0, 5, 3, 41, 0, 7, 17, 43, 29, 11, 0, 5, 13, 23, 31, 47, 19, 3, 0, 7, 11, 5, 0, 17, 0, 13, 7, 53, 0, 3, 0, 11, 37, 7, 0, 19, 23, 29, 13, 59, 17, 3, 11, 61, 41, 31, 5, 7, 0, 2, 43, 13, 0, 11, 19, 67, 5, 17, 0, 23, 0, 7, 47, 71, 13, 2, 29, 73, 3, 37, 0, 5, 0, 19, 17, 11, 31, 13, 0, 79, 53, 5, 23, 3, 0, 41, 11, 83, 0, 7, 13, 17, 19, 43, 0, 29, 7, 11, 59, 89, 0, 5, 0, 13, 61, 23, 37, 31, 17, 47, 7, 19, 0, 3, 0, 97, 13, 7, 0, 11, 0, 5, 67, 101, 29, 17, 41, 103, 23, 13, 19, 7, 0, 53, 71, 107, 43, 3, 31, 109, 73, 11, 17, 37, 0, 7, 5, 113, 0, 19, 0, 23, 11, 29, 0, 13, 47, 59, 79, 17, 0, 5, 0, 11, 3, 61, 7, 41, 19, 31, 83, 5, 0, 7, 23, 127, 17, 2, 0, 43, 37, 13, 29, 131, 0, 11, 53, 19, 89, 67, 0, 5, 0, 17, 13, 137, 11, 23, 0, 139, 31, 7, 0, 47, 0, 71, 19, 13, 41, 3, 17, 29, 97, 73, 0, 7, 59, 37, 11, 149, 23, 5, 43, 151, 101, 19, 61, 17]

private def nextPTable : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 13, 13, 17, 17, 17, 17, 19, 19, 23, 23, 23, 23, 29, 29, 29, 29, 29, 29, 31, 31, 37, 37, 37, 37, 37, 37, 41, 41, 41, 41, 43, 43, 47, 47, 47, 47, 53, 53, 53, 53, 53, 53, 59, 59, 59, 59, 59, 59, 61, 61, 67, 67, 67, 67, 67, 67, 71, 71, 71, 71, 73, 73, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 89, 89, 89, 89, 89, 89, 97, 97, 97, 97, 97, 97, 97, 97, 101, 101, 101, 101, 103, 103, 107, 107, 107, 107, 109, 109, 113, 113, 113, 113, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 131, 131, 131, 131, 137, 137, 137, 137, 137, 137, 139, 139, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 151, 151, 157, 157, 157, 157, 157, 157, 163, 163, 163, 163, 163, 163, 167, 167, 167, 167, 173, 173, 173, 173, 173, 173, 179, 179, 179, 179, 179, 179, 181, 181, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 193, 193, 197, 197, 197, 197, 199, 199, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 227, 227, 227, 227, 229, 229, 233, 233, 233, 233, 239, 239, 239, 239, 239, 239, 241, 241, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 257, 257, 257, 257, 257, 257, 263, 263, 263, 263, 263, 263, 269, 269, 269, 269, 269, 269, 271, 271, 277, 277, 277, 277, 277, 277, 281, 281, 281, 281, 283, 283, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307]

private def checkW : Bool :=
  (List.range 307).all fun m =>
    if m < 8 then true
    else
      let p := wTable.getD m 0
      if p == 0 then isPrimeB m
      else isPrimeB p && decide (m % p = 0)

private def checkNextP : Bool :=
  (List.range 307).all fun m =>
    if m < 8 then true
    else
      let q := nextPTable.getD m 0
      decide (m < q) && decide (q ≤ m + 14) && isPrimeB q

private def checkInj : Bool :=
  (List.range 307).all fun m =>
    if m < 8 then true
    else
      let p := wTable.getD m 0
      let q := nextPTable.getD m 0
      (List.range 14).all fun j =>
        if m + 1 + j < q then decide (p ≠ wTable.getD (m + 1 + j) 0)
        else true

private lemma hcheckW : checkW = true := by decide +kernel
private lemma hcheckNextP : checkNextP = true := by decide +kernel
private lemma hcheckInj : checkInj = true := by decide +kernel
private lemma hprime307 : Nat.Prime 307 := prime_of_isPrimeB (by omega) (by decide +kernel)

private lemma w_spec {m : ℕ} (h8 : 8 ≤ m) (h307 : m < 307) (hnp : ¬ m.Prime) :
    (wTable.getD m 0).Prime ∧ wTable.getD m 0 ∣ m := by
  have hm := List.all_eq_true.mp hcheckW m (List.mem_range.mpr h307)
  have hnot8 : ¬ m < 8 := by omega
  simp only [hnot8, ↓reduceIte] at hm
  by_cases hp0 : wTable.getD m 0 = 0
  · simp only [hp0, beq_self_eq_true, ↓reduceIte] at hm
    exact absurd (prime_of_isPrimeB (by omega) hm) hnp
  · have hbeq : (wTable.getD m 0 == 0) = false := beq_false_of_ne hp0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    have hdvd : wTable.getD m 0 ∣ m := Nat.dvd_of_mod_eq_zero hm.2
    have hple : wTable.getD m 0 ≤ m := Nat.le_of_dvd (by omega) hdvd
    exact ⟨prime_of_isPrimeB (by omega) hm.1, hdvd⟩

private lemma nextP_spec {m : ℕ} (h8 : 8 ≤ m) (h307 : m < 307) :
    m < nextPTable.getD m 0 ∧ nextPTable.getD m 0 ≤ m + 14 ∧ (nextPTable.getD m 0).Prime := by
  have hm := List.all_eq_true.mp hcheckNextP m (List.mem_range.mpr h307)
  have hnot8 : ¬ m < 8 := by omega
  simp only [hnot8, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1.1, hm.1.2, prime_of_isPrimeB (by omega) hm.2⟩

private lemma w_ne_of_lt_nextP {a b : ℕ} (h8 : 8 ≤ a) (h307 : a < 307)
    (hab : a < b) (hbq : b < nextPTable.getD a 0) :
    wTable.getD a 0 ≠ wTable.getD b 0 := by
  have hq := nextP_spec h8 h307
  have hm := List.all_eq_true.mp hcheckInj a (List.mem_range.mpr h307)
  have hnot8 : ¬ a < 8 := by omega
  simp only [hnot8, ↓reduceIte] at hm
  have hjlt : b - a - 1 < 14 := by omega
  have hj := List.all_eq_true.mp hm (b - a - 1) (List.mem_range.mpr hjlt)
  have hsum : a + 1 + (b - a - 1) = b := by omega
  rw [hsum] at hj
  simp only [hbq, ↓reduceIte, decide_eq_true_eq] at hj
  exact hj

end GrimmSmall300

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro n k hn300 T hn8 _ hcomp _ _ _ _
  have hnot_prime : ∀ i : Fin k, ¬ (n + i.val).Prime := fun i => (hcomp i).2
  have hnk : n + k ≤ 307 := by
    by_contra hgt
    have hi : 307 - n < k := by omega
    have hnp := hnot_prime ⟨307 - n, hi⟩
    have hEq : n + (307 - n) = 307 := by omega
    rw [hEq] at hnp
    exact hnp GrimmSmall300.hprime307
  let f : Fin k → ℕ := fun i => GrimmSmall300.wTable.getD (n + i.val) 0
  have hf_mem : ∀ i ∈ T, f i ∈ (n + i.val).primeFactors := by
    intro i _
    have h8 : 8 ≤ n + i.val := by omega
    have h307 : n + i.val < 307 := by omega
    have hw := GrimmSmall300.w_spec h8 h307 (hnot_prime i)
    exact Nat.mem_primeFactors.mpr ⟨hw.1, hw.2, by omega⟩
  have hf_inj : Set.InjOn f (T : Set (Fin k)) := by
    intro i _ j _ hEq
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hij | hji
    · have h8 : 8 ≤ n + i.val := by omega
      have h307 : n + i.val < 307 := by omega
      have hq := GrimmSmall300.nextP_spec h8 h307
      have hbq : n + j.val < GrimmSmall300.nextPTable.getD (n + i.val) 0 := by
        by_contra hge
        have hr : GrimmSmall300.nextPTable.getD (n + i.val) 0 - n < k := by omega
        have hnp := hnot_prime ⟨GrimmSmall300.nextPTable.getD (n + i.val) 0 - n, hr⟩
        have hsum : n + (GrimmSmall300.nextPTable.getD (n + i.val) 0 - n) =
            GrimmSmall300.nextPTable.getD (n + i.val) 0 := by omega
        rw [hsum] at hnp
        exact hnp hq.2.2
      exact GrimmSmall300.w_ne_of_lt_nextP h8 h307 (by omega) hbq hEq
    · have h8 : 8 ≤ n + j.val := by omega
      have h307 : n + j.val < 307 := by omega
      have hq := GrimmSmall300.nextP_spec h8 h307
      have hbq : n + i.val < GrimmSmall300.nextPTable.getD (n + j.val) 0 := by
        by_contra hge
        have hr : GrimmSmall300.nextPTable.getD (n + j.val) 0 - n < k := by omega
        have hnp := hnot_prime ⟨GrimmSmall300.nextPTable.getD (n + j.val) 0 - n, hr⟩
        have hsum : n + (GrimmSmall300.nextPTable.getD (n + j.val) 0 - n) =
            GrimmSmall300.nextPTable.getD (n + j.val) 0 := by omega
        rw [hsum] at hnp
        exact hnp hq.2.2
      exact GrimmSmall300.w_ne_of_lt_nextP h8 h307 (by omega) hbq hEq.symm
  have hsub : T.image f ⊆ T.biUnion (fun i => (n + i.val).primeFactors) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, hf_mem i hi⟩
  have hle_card : T.card ≤ (T.biUnion (fun i => (n + i.val).primeFactors)).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hsub
  omega
