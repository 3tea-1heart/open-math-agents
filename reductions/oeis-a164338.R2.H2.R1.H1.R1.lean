import OMAReductions.R_oeis_a164338_R2_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Finite.Basic

-- Reduction oeis-a164338.R2.H2.R1.H1.R1 of step oeis-a164338.R2.H2.R1.H1
-- Credit: @lemonsarebosses-alt
-- Structural reduction of R2.H2.R1.H1:
-- 1. Proves every injective RATS orbit has diverging digit lengths (tendsto infinity).
-- 2. Translates the mirrored zip/reverse weak-median condition into simple digit-count
--    bounds: 2 * count(< a) <= L and 2 * count(> a) <= L.
-- 3. Eliminates the digit-sum deviation term using max 1 (Nat.dist S (3L + 1)) <= 6 * L.
-- 4. Normalizes into RATS normal form mod 9, splitting into mod 9 = 0 (H1),
--    mod 9 = 3 (H2), and mod 9 = 1 (H3).

namespace OMA.R_oeis_a164338_R2_H2_R1_H1_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R1

/-- No RATS-normal multiple of 9 has an injective RATS trajectory. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 0 → ¬ Function.Injective (fun j : ℕ => (rats^[j]) n)

/-- No RATS-normal integer congruent to 3 mod 9 has an injective RATS trajectory. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 3 → ¬ Function.Injective (fun j : ℕ => (rats^[j]) n)

/-- Every RATS-normal integer congruent to 1 mod 9 whose RATS digit lengths diverge admits a
weak-median (3, 6, 3, 6, ...) stretch with logarithmic net digit growth (expressed via digit
counts and pure length bounds). -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) →
    ∃ s k : ℕ,
      let y := fun i : ℕ => (rats^[s + 2 * i]) n
      let D := Nat.digits 10
      let L := fun i => (D (y i)).length
      (∀ i, i ≤ k →
        2 * (D (y i)).countP (fun d => decide (d < 3)) ≤ L i ∧
        2 * (D (y i)).countP (fun d => decide (3 < d)) ≤ L i) ∧
      (∀ i, i < k →
        2 * (D (rats (y i))).countP (fun d => decide (d < 6)) ≤ (D (rats (y i))).length ∧
        2 * (D (rats (y i))).countP (fun d => decide (6 < d)) ≤ (D (rats (y i))).length) ∧
      4 ^ (L 0 + 4) * (6 * L k) < 4 ^ L k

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

/-- Shifting an injective RATS orbit preserves injectivity. -/
lemma injective_shift (n t : ℕ) (hinj : Function.Injective (fun j : ℕ => (rats^[j]) n)) :
    Function.Injective (fun j : ℕ => (rats^[j]) ((rats^[t]) n)) := by
  intro a b hab
  have h1 : (rats^[a + t]) n = (rats^[b + t]) n := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    exact hab
  have h2 := hinj h1
  omega

/-- Every injective RATS orbit has digit lengths tending to infinity. -/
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

lemma countP_append_le_left {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    l₁.countP p ≤ (l₁ ++ l₂).countP p := by
  rw [List.countP_append]
  omega

lemma countP_append_le_right {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    l₂.countP p ≤ (l₁ ++ l₂).countP p := by
  rw [List.countP_append]
  omega

/-- For a nonincreasing list, bounded counts below and above a imply the mirrored-pair
weak-median condition on l.zip l.reverse. -/
lemma weak_median_zip_reverse (l : List ℕ) (hsort : l.Pairwise (· ≥ ·)) (a : ℕ)
    (hlo : 2 * l.countP (fun d => decide (d < a)) ≤ l.length)
    (hhi : 2 * l.countP (fun d => decide (a < d)) ≤ l.length) :
    ∀ p ∈ l.zip l.reverse, (p.1 ≤ a ∨ p.2 ≤ a) ∧ (a ≤ p.1 ∨ a ≤ p.2) := by
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hil : i < l.length := by simpa using hi
  have hrev_idx : l.length - 1 - i < l.length := by omega
  have hp1 : (l.zip l.reverse)[i].1 = l[i] := by simp [List.getElem_zip]
  have hp2 : (l.zip l.reverse)[i].2 = l[l.length - 1 - i] := by
    simp [List.getElem_zip, List.getElem_reverse]
  rw [hp1, hp2]
  constructor
  · by_contra hboth
    have h1 : a < l[i] := by omega
    have h2 : a < l[l.length - 1 - i] := by omega
    let m := max i (l.length - 1 - i)
    have hm_lt : m < l.length := by omega
    have hm_gt : a < l[m] := by
      rcases le_total i (l.length - 1 - i) with hle | hle
      · have : m = l.length - 1 - i := max_eq_right hle
        simpa [this] using h2
      · have : m = i := max_eq_left hle
        simpa [this] using h1
    have htake_all : ∀ x ∈ l.take (m + 1), decide (a < x) = true := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hjl : j < l.length := by
        simp only [List.length_take] at hj
        omega
      have hjm : j ≤ m := by
        simp only [List.length_take] at hj
        omega
      have hge : l[j] ≥ l[m] := by
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort j m hjl hm_lt hlt
      simp only [List.getElem_take, decide_eq_true_eq]
      omega
    have htake_count : (l.take (m + 1)).countP (fun d => decide (a < d)) = m + 1 := by
      rw [List.countP_eq_length.mpr htake_all, List.length_take]
      omega
    have hle_count : (l.take (m + 1)).countP (fun d => decide (a < d)) ≤
        l.countP (fun d => decide (a < d)) := by
      conv_rhs => rw [← List.take_append_drop (m + 1) l]
      exact countP_append_le_left _ _ _
    omega
  · by_contra hboth
    have h1 : l[i] < a := by omega
    have h2 : l[l.length - 1 - i] < a := by omega
    let r := min i (l.length - 1 - i)
    have hr_lt : r < l.length := by omega
    have hr_lt_a : l[r] < a := by
      rcases le_total i (l.length - 1 - i) with hle | hle
      · have : r = i := min_eq_left hle
        simpa [this] using h1
      · have : r = l.length - 1 - i := min_eq_right hle
        simpa [this] using h2
    have hdrop_all : ∀ x ∈ l.drop r, decide (x < a) = true := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hjl : r + j < l.length := by
        simp only [List.length_drop] at hj
        omega
      have hle : l[r + j] ≤ l[r] := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp
        · exact List.pairwise_iff_getElem.mp hsort r (r + j) hr_lt hjl (by omega)
      simp only [List.getElem_drop, decide_eq_true_eq]
      omega
    have hdrop_count : (l.drop r).countP (fun d => decide (d < a)) = l.length - r := by
      rw [List.countP_eq_length.mpr hdrop_all, List.length_drop]
    have hle_count : (l.drop r).countP (fun d => decide (d < a)) ≤
        l.countP (fun d => decide (d < a)) := by
      conv_rhs => rw [← List.take_append_drop r l]
      exact countP_append_le_right _ _ _
    omega

lemma sum_ge_length_of_pos (l : List ℕ) (hpos : ∀ d ∈ l, 0 < d) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hpos a List.mem_cons_self
    have ht := ih (fun d hd => hpos d (List.mem_cons_of_mem a hd))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma sum_le_nine_mul_length (l : List ℕ) (hlt : ∀ d ∈ l, d < 10) : l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hlt a List.mem_cons_self
    have ht := ih (fun d hd => hlt d (List.mem_cons_of_mem a hd))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma max_dist_le_six_mul_length (x : ℕ) (hx : 0 < x) (hpos : ∀ d ∈ Nat.digits 10 x, 0 < d) :
    max 1 (Nat.dist (Nat.digits 10 x).sum (3 * (Nat.digits 10 x).length + 1)) ≤
      6 * (Nat.digits 10 x).length := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hL : 1 ≤ (Nat.digits 10 x).length := List.length_pos_of_ne_nil hne
  have hlo := sum_ge_length_of_pos (Nat.digits 10 x) hpos
  have hhi := sum_le_nine_mul_length (Nat.digits 10 x) (fun d hd => Nat.digits_lt_base (by decide) hd)
  unfold Nat.dist
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a164338_R2_H2_R1.H1 := by
  intro h1 h2 h3 n hn hinj
  have hnpos : 0 < n := by omega
  obtain ⟨t, ht1, _, hmod⟩ := normalize_mod_nine_pos n
  have hnorm := rats_normal_iter_of_pos n hnpos t ht1
  have hinj' := injective_shift n t hinj
  rcases hmod with h0 | h3' | h1'
  · exact False.elim (h1 _ hnorm.1 hnorm.2.1 hnorm.2.2 h0 hinj')
  · exact False.elim (h2 _ hnorm.1 hnorm.2.1 hnorm.2.2 h3' hinj')
  · have htend := injective_implies_tendsto_digits _ hinj'
    obtain ⟨s, k, h3med, h6med, hlen⟩ := h3 _ hnorm.1 hnorm.2.1 hnorm.2.2 h1' htend
    refine ⟨t + s, k, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      have heq : (rats^[t + s + 2 * i]) n = (rats^[s + 2 * i]) ((rats^[t]) n) := by
        rw [show t + s + 2 * i = (s + 2 * i) + t by omega, Function.iterate_add_apply]
      rw [heq]
      have hni := rats_normal_iter_of_pos n hnpos (t + s + 2 * i) (by omega)
      rw [heq] at hni
      have hmed := h3med i hi
      exact ⟨hni.1, hni.2.1, hni.2.2,
        weak_median_zip_reverse _ hni.2.1 3 hmed.1 hmed.2⟩
    · intro i hi
      dsimp only
      have heq : (rats^[t + s + 2 * i]) n = (rats^[s + 2 * i]) ((rats^[t]) n) := by
        rw [show t + s + 2 * i = (s + 2 * i) + t by omega, Function.iterate_add_apply]
      rw [heq]
      have hni := rats_normal_of_pos ((rats^[s + 2 * i]) ((rats^[t]) n))
        (rats_iter_pos _ (s + 2 * i) hnorm.1)
      have hmed := h6med i hi
      exact ⟨hni.1, hni.2.1, hni.2.2,
        weak_median_zip_reverse _ hni.2.1 6 hmed.1 hmed.2⟩
    · have heq0 : (rats^[t + s + 2 * 0]) n = (rats^[s + 2 * 0]) ((rats^[t]) n) := by
        rw [show t + s + 2 * 0 = (s + 2 * 0) + t by omega, Function.iterate_add_apply]
      have heqk : (rats^[t + s + 2 * k]) n = (rats^[s + 2 * k]) ((rats^[t]) n) := by
        rw [show t + s + 2 * k = (s + 2 * k) + t by omega, Function.iterate_add_apply]
      dsimp only
      rw [heq0, heqk]
      have hnk := rats_normal_iter_of_pos n hnpos (t + s + 2 * k) (by omega)
      rw [heqk] at hnk
      have hdist := max_dist_le_six_mul_length _ hnk.1 hnk.2.2
      calc
        4 ^ ((Nat.digits 10 ((rats^[s + 2 * 0]) ((rats^[t]) n))).length + 4) *
            max 1 (Nat.dist (Nat.digits 10 ((rats^[s + 2 * k]) ((rats^[t]) n))).sum
              (3 * (Nat.digits 10 ((rats^[s + 2 * k]) ((rats^[t]) n))).length + 1))
          ≤ 4 ^ ((Nat.digits 10 ((rats^[s + 2 * 0]) ((rats^[t]) n))).length + 4) *
              (6 * (Nat.digits 10 ((rats^[s + 2 * k]) ((rats^[t]) n))).length) :=
            Nat.mul_le_mul_left _ hdist
        _ < 4 ^ (Nat.digits 10 ((rats^[s + 2 * k]) ((rats^[t]) n))).length := hlen

end OMA.R_oeis_a164338_R2_H2_R1_H1_R1
