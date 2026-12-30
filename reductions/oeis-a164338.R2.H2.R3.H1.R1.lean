import OMAReductions.R_oeis_a164338_R2_H2_R3
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Finite.Basic

-- Reduction oeis-a164338.R2.H2.R3.H1.R1 of step oeis-a164338.R2.H2.R3.H1
-- Credit: @lemonsarebosses-alt
-- Structural reduction of R2.H2.R3.H1:
-- 1. Proves every injective RATS orbit has diverging digit lengths (tendsto infinity).
-- 2. Proves along any aligned stretch of length k, f(2k) = f(0) + k, and reduces the
--    quadratic threshold 4^23 * f(2k)^2 < 4^k to the linear-vs-exponential bound
--    2^23 * (f(0) + k) < 2^k.
-- 3. Normalizes into RATS normal form mod 9, splitting into mod 9 = 0 (H1),
--    mod 9 = 3 (H2), and mod 9 = 1 (H3).

namespace OMA.R_oeis_a164338_R2_H2_R3_H1_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R3

/-- No RATS-normal multiple of 9 has an injective RATS trajectory. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 0 → ¬ Function.Injective (fun j : ℕ => (rats^[j]) n)

/-- No RATS-normal integer congruent to 3 mod 9 has an injective RATS trajectory. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 3 → ¬ Function.Injective (fun j : ℕ => (rats^[j]) n)

/-- Every RATS-normal integer congruent to 1 mod 9 whose RATS digit lengths diverge admits
an aligned stretch of length k starting at digit length >= 241 with 2^23 * (f 0 + k) < 2^k. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) →
    ∃ s k : ℕ,
      let f := fun j : ℕ => (Nat.digits 10 ((rats^[s + j]) n)).length
      241 ≤ f 0 ∧ 2 ^ 23 * (f 0 + k) < 2 ^ k ∧
      ∀ i : ℕ, i < k → f (2 * i + 1) = f (2 * i) ∧ f (2 * i + 2) = f (2 * i) + 1

lemma ofDigits_mod_nine (l : List ℕ) : Nat.ofDigits 10 l % 9 = l.sum % 9 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [Nat.ofDigits_cons, List.sum_cons]
    omega

lemma ofDigits_perm_mod_nine (n : ℕ) (l : List ℕ) (h : l.Perm (Nat.digits 10 n)) :
    Nat.ofDigits 10 l % 9 = n % 9 := by
  rw [ofDigits_mod_nine, h.sum_eq, ← ofDigits_mod_nine, Nat.ofDigits_digits]

lemma rats_mod_nine (n : ℕ) : rats n % 9 = (2 * n) % 9 := by
  unfold rats
  dsimp only
  rw [ofDigits_perm_mod_nine _ _ (List.mergeSort_perm _ _)]
  have hrev := ofDigits_perm_mod_nine n _ (List.reverse_perm (l := Nat.digits 10 n))
  omega

lemma rats_iter_mod_nine (n k : ℕ) : (rats^[k + 1]) n % 9 = (2 * (rats^[k]) n) % 9 := by
  rw [Function.iterate_succ_apply', rats_mod_nine]

lemma ofDigits_eq_zero_imp_sum_eq_zero (l : List ℕ) (h : Nat.ofDigits 10 l = 0) :
    l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [Nat.ofDigits_cons] at h
    rw [List.sum_cons]
    have ht : Nat.ofDigits 10 t = 0 := by omega
    have hts : t.sum = 0 := ih ht
    omega

lemma sum_eq_zero_imp_ofDigits_eq_zero (l : List ℕ) (h : l.sum = 0) :
    Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons]
    have ht : t.sum = 0 := by omega
    have htd : Nat.ofDigits 10 t = 0 := ih ht
    omega

lemma rats_pos (n : ℕ) (hn : 0 < n) : 0 < rats n := by
  by_contra h0
  have hz : rats n = 0 := by omega
  unfold rats at hz
  dsimp only at hz
  have hs1 := ofDigits_eq_zero_imp_sum_eq_zero _ hz
  rw [(List.mergeSort_perm _ _).sum_eq] at hs1
  have hm0 := sum_eq_zero_imp_ofDigits_eq_zero _ hs1
  rw [Nat.ofDigits_digits] at hm0
  omega

lemma rats_iter_pos (n k : ℕ) (hn : 0 < n) : 0 < (rats^[k]) n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact rats_pos _ ih

lemma normalize_mod_nine_pos (n : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 6 ∧
      ((rats^[t]) n % 9 = 0 ∨ (rats^[t]) n % 9 = 3 ∨ (rats^[t]) n % 9 = 1) := by
  have h1 := rats_iter_mod_nine n 0
  have h2 := rats_iter_mod_nine n 1
  have h3 := rats_iter_mod_nine n 2
  have h4 := rats_iter_mod_nine n 3
  have h5 := rats_iter_mod_nine n 4
  have h6 := rats_iter_mod_nine n 5
  simp only [Nat.reduceAdd, Function.iterate_zero, id_eq] at h1 h2 h3 h4 h5 h6
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  by_cases c1 : n % 9 = 0 ∨ n % 9 = 6 ∨ n % 9 = 5
  · refine ⟨1, by decide, by decide, ?_⟩
    rcases c1 with h | h | h <;> omega
  by_cases c2 : n % 9 = 3 ∨ n % 9 = 7
  · refine ⟨2, by decide, by decide, ?_⟩
    rcases c2 with h | h <;> omega
  by_cases c3 : n % 9 = 8
  · exact ⟨3, by decide, by decide, Or.inr (Or.inr (by omega))⟩
  by_cases c4 : n % 9 = 4
  · exact ⟨4, by decide, by decide, Or.inr (Or.inr (by omega))⟩
  by_cases c5 : n % 9 = 2
  · exact ⟨5, by decide, by decide, Or.inr (Or.inr (by omega))⟩
  have c6 : n % 9 = 1 := by omega
  exact ⟨6, by decide, by decide, Or.inr (Or.inr (by omega))⟩

lemma digits_ofDigits_sorted (l : List ℕ) (hsort : l.Pairwise (· ≥ ·))
    (hlt : ∀ d ∈ l, d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 l) = l.filter (fun d => decide (0 < d)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hsort
    have ha_lt : a < 10 := hlt a List.mem_cons_self
    have ht_lt : ∀ d ∈ t, d < 10 := fun d hd => hlt d (List.mem_cons_of_mem a hd)
    by_cases ha0 : a = 0
    · subst ha0
      have ht0 : ∀ d ∈ t, d = 0 := fun d hd => Nat.eq_zero_of_le_zero (hsort.1 d hd)
      have hsum : (0 :: t).sum = 0 := by
        simp [List.sum_eq_zero_iff]
        exact ht0
      have hof : Nat.ofDigits 10 (0 :: t) = 0 := sum_eq_zero_imp_ofDigits_eq_zero _ hsum
      have hfilt : (0 :: t).filter (fun d => decide (0 < d)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · decide
        · simp [ht0 d hd]
      rw [hof, hfilt]
      simp
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have hof_pos : Nat.ofDigits 10 (a :: t) ≠ 0 := by
        rw [Nat.ofDigits_cons]
        omega
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hof_pos]
      have hmod : Nat.ofDigits 10 (a :: t) % 10 = a := by
        rw [Nat.ofDigits_cons]
        omega
      have hdiv : Nat.ofDigits 10 (a :: t) / 10 = Nat.ofDigits 10 t := by
        rw [Nat.ofDigits_cons]
        omega
      rw [hmod, hdiv, ih hsort.2 ht_lt, List.filter_cons, if_pos (by simpa using ha_pos)]

lemma digits_rats_eq (n : ℕ) :
    Nat.digits 10 (rats n) =
      ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).mergeSort
        (fun a b => decide (b ≤ a))).filter (fun d => decide (0 < d)) := by
  unfold rats
  dsimp only
  apply digits_ofDigits_sorted
  · exact List.pairwise_mergeSort' (· ≥ ·) _
  · intro d hd
    have hmem := (List.mergeSort_perm _ _).mem_iff.mp hd
    exact Nat.digits_lt_base (by decide) hmem

lemma rats_normal_of_pos (n : ℕ) (hn : 0 < n) :
    0 < rats n ∧ (Nat.digits 10 (rats n)).Pairwise (· ≥ ·) ∧
      ∀ d ∈ Nat.digits 10 (rats n), 0 < d := by
  refine ⟨rats_pos n hn, ?_, ?_⟩
  · rw [digits_rats_eq]
    exact (List.pairwise_mergeSort' (· ≥ ·) _).filter _
  · intro d hd
    rw [digits_rats_eq, List.mem_filter] at hd
    exact of_decide_eq_true hd.2

lemma rats_normal_iter_of_pos (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) :
    0 < (rats^[k]) n ∧ (Nat.digits 10 ((rats^[k]) n)).Pairwise (· ≥ ·) ∧
      ∀ d ∈ Nat.digits 10 ((rats^[k]) n), 0 < d := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact rats_normal_of_pos _ (rats_iter_pos n m hn)

lemma injective_shift (n t : ℕ) (hinj : Function.Injective (fun j : ℕ => (rats^[j]) n)) :
    Function.Injective (fun j : ℕ => (rats^[j]) ((rats^[t]) n)) := by
  intro a b hab
  have h1 : (rats^[a + t]) n = (rats^[b + t]) n := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    exact hab
  have h2 := hinj h1
  omega

lemma injective_implies_tendsto_digits (n : ℕ)
    (hinj : Function.Injective (fun j : ℕ => (rats^[j]) n)) :
    ∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length := by
  intro B
  have hfin : {j : ℕ | (rats^[j]) n < 10 ^ B}.Finite :=
    (Set.finite_lt_nat (10 ^ B)).preimage hinj.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun j hj => ?_⟩
  by_contra hlt
  have hlen : (Nat.digits 10 ((rats^[j]) n)).length < B := by omega
  have hval : (rats^[j]) n < 10 ^ B :=
    lt_of_lt_of_le (Nat.lt_base_pow_length_digits (b := 10) (by decide))
      (Nat.pow_le_pow_right (by decide) (le_of_lt hlen))
  have hjm : j ≤ M := hM hval
  omega

/-- Along an aligned stretch of k pairs, the digit length increases by exactly k. -/
lemma aligned_length_eq (f : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, f (2 * i + 1) = f (2 * i) ∧ f (2 * i + 2) = f (2 * i) + 1) :
    f (2 * k) = f 0 + k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun i hi => h i (by omega))
    have hstep := (h m (by omega)).2
    have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hidx, hstep, hm]
    omega

/-- Squaring reduces the quadratic threshold 4^23 * (L + k)^2 < 4^k to 2^23 * (L + k) < 2^k. -/
lemma pow_four_bound_of_pow_two (L k : ℕ) (h : 2 ^ 23 * (L + k) < 2 ^ k) :
    4 ^ 23 * (L + k) ^ 2 < 4 ^ k := by
  have hsq : (2 ^ 23 * (L + k)) ^ 2 < (2 ^ k) ^ 2 := Nat.pow_lt_pow_left h (by decide)
  have h1 : (2 ^ 23 * (L + k)) ^ 2 = 4 ^ 23 * (L + k) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (2 : ℕ) ^ (23 * 2) = (2 ^ 2) ^ 23 by rw [← pow_mul]]
    norm_num
  have h2 : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a164338_R2_H2_R3.H1 := by
  intro h1 h2 h3 n hn hinj
  have hnpos : 0 < n := by omega
  obtain ⟨t, ht1, _, hmod⟩ := normalize_mod_nine_pos n
  have hnorm := rats_normal_iter_of_pos n hnpos t ht1
  have hinj' := injective_shift n t hinj
  rcases hmod with h0 | h3' | h1'
  · exact False.elim (h1 _ hnorm.1 hnorm.2.1 hnorm.2.2 h0 hinj')
  · exact False.elim (h2 _ hnorm.1 hnorm.2.1 hnorm.2.2 h3' hinj')
  · have htend := injective_implies_tendsto_digits _ hinj'
    obtain ⟨s, k, h241, hpow2, halign⟩ := h3 _ hnorm.1 hnorm.2.1 hnorm.2.2 h1' htend
    refine ⟨t + s, k, ?_, ?_, ?_⟩
    · dsimp only
      have heq0 : (rats^[t + s + 0]) n = (rats^[s + 0]) ((rats^[t]) n) := by
        rw [show t + s + 0 = (s + 0) + t by omega, Function.iterate_add_apply]
      rw [heq0]
      exact h241
    · dsimp only
      have heq : ∀ j, (rats^[t + s + j]) n = (rats^[s + j]) ((rats^[t]) n) := fun j => by
        rw [show t + s + j = (s + j) + t by omega, Function.iterate_add_apply]
      rw [heq (2 * k)]
      have hlen2k := aligned_length_eq
        (fun j => (Nat.digits 10 ((rats^[s + j]) ((rats^[t]) n))).length) k halign
      rw [hlen2k]
      exact pow_four_bound_of_pow_two _ k hpow2
    · intro i hi
      dsimp only
      have heq : ∀ j, (rats^[t + s + j]) n = (rats^[s + j]) ((rats^[t]) n) := fun j => by
        rw [show t + s + j = (s + j) + t by omega, Function.iterate_add_apply]
      rw [heq (2 * i + 1), heq (2 * i), heq (2 * i + 2)]
      exact halign i hi

end OMA.R_oeis_a164338_R2_H2_R3_H1_R1
