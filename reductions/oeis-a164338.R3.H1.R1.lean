import OMAReductions.R_oeis_a164338_R3
import Mathlib.Data.Nat.Digits.Lemmas

-- Reduction oeis-a164338.R3.H1.R1 of step oeis-a164338.R3.H1
-- Credit: @lemonsarebosses-alt
-- Structural reduction of R3.H1:
-- 1. Proves every RATS output on a positive integer is in RATS normal form
--    (positive, nonincreasing little-endian digits, no zeros).
-- 2. Characterizes single-step digit gain: for positive x, len(rats x) = len x + 1
--    forces minDigit(x) + maxDigit(x) >= 11 and 1 ∈ Nat.digits 10 (rats x)
--    (in particular, any RATS-normal word containing digit 1 cannot gain a digit).
-- 3. Proves shift invariance of escape and bounded-deficit, and frequent_gain.
-- 4. Normalizes any escaping orbit into RATS normal form with residue 0, 3, or 1 mod 9,
--    splitting R3.H1 into: no escape for mod 9 = 0 (H1), no escape for mod 9 = 3 (H2),
--    and bounded-deficit for escaping mod 9 = 1 RATS-normal trajectories (H3).

namespace OMA.R_oeis_a164338_R3_H1_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R3

/-- No RATS-normal multiple of 9 has an escaping RATS trajectory. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 0 →
    ¬ (∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length)

/-- No RATS-normal integer congruent to 3 mod 9 has an escaping RATS trajectory. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 3 →
    ¬ (∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length)

/-- Every escaping RATS-normal integer congruent to 1 mod 9 has bounded digit-growth deficit. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length) →
    ∃ C : ℕ, ∀ k : ℕ, k ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length + C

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

/-- Reading the base-10 digits of a nonincreasing list of base-10 digits drops its trailing zeros. -/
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

lemma rats_digits_length_le (n : ℕ) :
    (Nat.digits 10 (rats n)).length ≤ (Nat.digits 10 n).length + 1 := by
  let L := (Nat.digits 10 n).length
  have hn : n < 10 ^ L := by
    simpa [L] using Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := n)
  have hrev : Nat.ofDigits 10 (Nat.digits 10 n).reverse < 10 ^ L := by
    simpa [L] using Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
      (l := (Nat.digits 10 n).reverse) (fun d hd => Nat.digits_lt_base (by decide) (by simpa using hd))
  have hsum : n + Nat.ofDigits 10 (Nat.digits 10 n).reverse < 10 ^ (L + 1) := by
    rw [pow_succ]
    omega
  have hlen_sum : (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).length ≤ L + 1 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 hsum
  rw [digits_rats_eq]
  calc
    (((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).mergeSort
        (fun a b => decide (b ≤ a))).filter (fun d => decide (0 < d))).length
      ≤ ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).mergeSort
          (fun a b => decide (b ≤ a))).length := List.length_filter_le _ _
    _ = (Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).length :=
        List.length_mergeSort _
    _ ≤ L + 1 := hlen_sum

lemma ofDigits_lt_top_mul_pow (l : List ℕ) (hne : l ≠ []) (hlt : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < (l.getLast hne + 1) * 10 ^ (l.length - 1) := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      simp [Nat.ofDigits_cons]
    | cons b u =>
      have htne : b :: u ≠ [] := List.cons_ne_nil b u
      have hlast : (a :: b :: u).getLast hne = (b :: u).getLast htne := rfl
      have ha : a < 10 := hlt a List.mem_cons_self
      have ht : Nat.ofDigits 10 (b :: u) < ((b :: u).getLast htne + 1) * 10 ^ ((b :: u).length - 1) :=
        ih htne (fun d hd => hlt d (List.mem_cons_of_mem a hd))
      rw [hlast, Nat.ofDigits_cons]
      have hpow : 10 ^ ((a :: b :: u).length - 1) = 10 * 10 ^ ((b :: u).length - 1) := by
        simp [pow_succ']
      rw [hpow]
      have hmul : ((b :: u).getLast htne + 1) * (10 * 10 ^ ((b :: u).length - 1)) =
          10 * (((b :: u).getLast htne + 1) * 10 ^ ((b :: u).length - 1)) := by ring
      omega

lemma digit_mem_of_div_pos (s k : ℕ) (hk : 10 ^ k ≤ s) :
    s / 10 ^ k % 10 ∈ Nat.digits 10 s := by
  induction k generalizing s with
  | zero =>
    have hs : s ≠ 0 := by
      simp at hk
      omega
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hs]
    simp
  | succ k ih =>
    have hs : s ≠ 0 := by
      have hpos : 0 < 10 ^ (k + 1) := by positivity
      omega
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hs]
    apply List.mem_cons_of_mem
    have hdiv_ge : 10 ^ k ≤ s / 10 := by
      rw [pow_succ'] at hk
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).2 (by omega)
    have hstep := ih (s / 10) hdiv_ge
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hstep

lemma filter_length_eq_imp_forall {α : Type*} (p : α → Bool) (l : List α)
    (h : (l.filter p).length = l.length) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    cases hp : p a with
    | false =>
      simp [hp] at h
      have hle := List.length_filter_le p t
      omega
    | true =>
      simp [hp] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hp
      · exact h x hxt

/-- If a positive number gains a digit in one RATS step, then the sum of its most and least
significant digits is at least 11, and the resulting RATS output contains the digit 1. -/
lemma gain_implies_min_add_max_ge_11 (x : ℕ) (hx : 0 < x)
    (hgain : (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length + 1) :
    let hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    11 ≤ (Nat.digits 10 x).getLast hne + x % 10 ∧ 1 ∈ Nat.digits 10 (rats x) := by
  intro hne
  let L := (Nat.digits 10 x).length
  have hLpos : 1 ≤ L := List.length_pos_of_ne_nil hne
  let rev := Nat.ofDigits 10 (Nat.digits 10 x).reverse
  let s := x + rev
  have hx_lt : x < 10 ^ L := by
    simpa [L] using Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := x)
  have hrev_lt : rev < 10 ^ L := by
    simpa [L, rev] using Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
      (l := (Nat.digits 10 x).reverse) (fun d hd => Nat.digits_lt_base (by decide) (by simpa using hd))
  have hs_lt : s < 2 * 10 ^ L := by omega
  have hs_len_le : (Nat.digits 10 s).length ≤ L + 1 := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
    rw [pow_succ]
    omega
  have hms_perm : ((Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a))).Perm (Nat.digits 10 s) :=
    List.mergeSort_perm _ _
  have hfilt_len : (((Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a))).filter
      (fun d => decide (0 < d))).length = L + 1 := by
    simpa [L, rev, s, digits_rats_eq] using hgain
  have hs_len_ge : L + 1 ≤ (Nat.digits 10 s).length := by
    calc
      L + 1 = (((Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a))).filter
          (fun d => decide (0 < d))).length := hfilt_len.symm
      _ ≤ ((Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a))).length :=
          List.length_filter_le _ _
      _ = (Nat.digits 10 s).length := List.length_mergeSort _
  have hs_len : (Nat.digits 10 s).length = L + 1 := le_antisymm hs_len_le hs_len_ge
  have hs_ge : 10 ^ L ≤ s := (Nat.lt_digits_length_iff (by decide : 1 < 10) s).1 (by omega)
  have hno_zero : ∀ d ∈ Nat.digits 10 s, 0 < d := by
    intro d hd
    have hd_ms : d ∈ (Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a)) := hms_perm.mem_iff.mpr hd
    have hlen_eq : (((Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a))).filter
        (fun d => decide (0 < d))).length =
        ((Nat.digits 10 s).mergeSort (fun a b => decide (b ≤ a))).length := by
      rw [hfilt_len, List.length_mergeSort, hs_len]
    exact of_decide_eq_true (filter_length_eq_imp_forall _ _ hlen_eq d hd_ms)
  have h1_mem_s : 1 ∈ Nat.digits 10 s := by
    have hdiv : s / 10 ^ L = 1 := Nat.div_eq_of_lt_le (by simpa using hs_ge) (by simpa using hs_lt)
    have hm := digit_mem_of_div_pos s L hs_ge
    simpa [hdiv] using hm
  have h1_mem_rats : 1 ∈ Nat.digits 10 (rats x) := by
    rw [digits_rats_eq, List.mem_filter]
    exact ⟨hms_perm.mem_iff.mpr h1_mem_s, by decide⟩
  refine ⟨?_, h1_mem_rats⟩
  let a := (Nat.digits 10 x).getLast hne
  let b := x % 10
  have hx_top : x < (a + 1) * 10 ^ (L - 1) := by
    have h := ofDigits_lt_top_mul_pow (Nat.digits 10 x) hne
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    simpa [Nat.ofDigits_digits, L, a] using h
  have hrev_ne : (Nat.digits 10 x).reverse ≠ [] := by simpa using hne
  have hrev_last : (Nat.digits 10 x).reverse.getLast hrev_ne = b := by
    rw [List.getLast_reverse]
    have hcons := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : x ≠ 0)
    simp [hcons, b]
  have hrev_top : rev < (b + 1) * 10 ^ (L - 1) := by
    have h := ofDigits_lt_top_mul_pow (Nat.digits 10 x).reverse hrev_ne
      (fun d hd => Nat.digits_lt_base (by decide) (by simpa using hd))
    simpa [rev, L, hrev_last] using h
  have hpowL : 10 ^ L = 10 * 10 ^ (L - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hLpos]
  have hab_ge9 : 9 ≤ a + b := by
    have h1 : 10 * 10 ^ (L - 1) < (a + b + 2) * 10 ^ (L - 1) := by
      calc 10 * 10 ^ (L - 1) = 10 ^ L := hpowL.symm
        _ ≤ s := hs_ge
        _ < (a + 1) * 10 ^ (L - 1) + (b + 1) * 10 ^ (L - 1) := by omega
        _ = (a + b + 2) * 10 ^ (L - 1) := by ring
    have hpos : 0 < 10 ^ (L - 1) := by positivity
    nlinarith
  have hab_ne9 : a + b ≠ 9 := by
    intro h9
    have hs_hi : s < 11 * 10 ^ (L - 1) := by
      calc s < (a + 1) * 10 ^ (L - 1) + (b + 1) * 10 ^ (L - 1) := by omega
        _ = (a + b + 2) * 10 ^ (L - 1) := by ring
        _ = 11 * 10 ^ (L - 1) := by rw [h9]
    have hs_lo : 10 * 10 ^ (L - 1) ≤ s := by rwa [← hpowL]
    have hdiv : s / 10 ^ (L - 1) = 10 := Nat.div_eq_of_lt_le hs_lo hs_hi
    have hmem0 : 0 ∈ Nat.digits 10 s := by
      have hm := digit_mem_of_div_pos s (L - 1) (by
        have hpos : 0 < 10 ^ (L - 1) := by positivity
        omega)
      simpa [hdiv] using hm
    exact absurd (hno_zero 0 hmem0) (by decide)
  have hrev_mod : rev % 10 = a := by
    have hrev_eq : (Nat.digits 10 x).reverse = a :: (Nat.digits 10 x).dropLast.reverse := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp [a]
    have ha_lt : a < 10 := Nat.digits_lt_base (by decide) (List.getLast_mem hne)
    rw [show rev = Nat.ofDigits 10 (a :: (Nat.digits 10 x).dropLast.reverse) by simp [rev, hrev_eq],
      Nat.ofDigits_cons]
    omega
  have hab_ne10 : a + b ≠ 10 := by
    intro h10
    have hs_mod : s % 10 = 0 := by
      have : s = x + rev := rfl
      omega
    have hmem0 : 0 ∈ Nat.digits 10 s := by
      have hm := digit_mem_of_div_pos s 0 (by
        have : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
        omega)
      simpa [hs_mod] using hm
    exact absurd (hno_zero 0 hmem0) (by decide)
  omega

/-- Any RATS-normal number containing the digit 1 cannot gain a digit in one RATS step. -/
lemma no_gain_of_one_mem (x : ℕ) (hx : 0 < x) (hsort : (Nat.digits 10 x).Pairwise (· ≥ ·))
    (h1 : 1 ∈ Nat.digits 10 x) :
    (Nat.digits 10 (rats x)).length ≤ (Nat.digits 10 x).length := by
  have hle := rats_digits_length_le x
  by_contra hgt
  have hgain : (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length + 1 := by omega
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have h11 := (gain_implies_min_add_max_ge_11 x hx hgain).1
  have hlast_le1 : (Nat.digits 10 x).getLast hne ≤ 1 := by
    rw [← List.dropLast_append_getLast hne] at hsort h1
    rw [List.pairwise_append] at hsort
    rw [List.mem_append] at h1
    rcases h1 with h1' | h1'
    · exact hsort.2.2 1 h1' _ (by simp)
    · simp only [List.mem_singleton] at h1'
      omega
  have hmod_lt : x % 10 < 10 := Nat.mod_lt x (by decide)
  omega

lemma escapes_step (n : ℕ)
    (he : ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) (rats n))).length := by
  intro B
  obtain ⟨K, hK⟩ := he (B + 1)
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hK (k + 1) (by omega)
  have h2 : (Nat.digits 10 ((rats^[2 * (k + 1)]) n)).length ≤
      (Nat.digits 10 ((rats^[2 * k]) (rats n))).length + 1 := by
    have heq : (rats^[2 * (k + 1)]) n = rats ((rats^[2 * k]) (rats n)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply]
    rw [heq]
    exact rats_digits_length_le _
  omega

lemma escapes_shift (n t : ℕ)
    (he : ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) ((rats^[t]) n))).length := by
  induction t with
  | zero => exact he
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact escapes_step _ ih

lemma boundedDeficit_of_step (n : ℕ)
    (hb : ∃ C : ℕ, ∀ k : ℕ, k ≤ (Nat.digits 10 ((rats^[2 * k]) (rats n))).length + C) :
    ∃ C : ℕ, ∀ k : ℕ, k ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length + C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C + 1, fun k => ?_⟩
  have h1 := hC k
  have h2 : (Nat.digits 10 ((rats^[2 * k]) (rats n))).length ≤
      (Nat.digits 10 ((rats^[2 * k]) n)).length + 1 := by
    have heq : (rats^[2 * k]) (rats n) = rats ((rats^[2 * k]) n) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [heq]
    exact rats_digits_length_le _
  omega

lemma boundedDeficit_of_shift (n t : ℕ)
    (hb : ∃ C : ℕ, ∀ k : ℕ, k ≤ (Nat.digits 10 ((rats^[2 * k]) ((rats^[t]) n))).length + C) :
    ∃ C : ℕ, ∀ k : ℕ, k ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length + C := by
  induction t generalizing n with
  | zero => exact hb
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hb
    exact boundedDeficit_of_step n (ih (rats n) hb)

/-- Every escaping trajectory gains a digit on infinitely many two-step pairs. -/
lemma frequent_gain (n : ℕ)
    (he : ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length) :
    ∀ N : ℕ, ∃ k ≥ N,
      (Nat.digits 10 ((rats^[2 * (k + 1)]) n)).length =
        (Nat.digits 10 ((rats^[2 * k]) n)).length + 1 := by
  intro N
  by_contra hno
  push Not at hno
  have hle : ∀ k ≥ N, (Nat.digits 10 ((rats^[2 * k]) n)).length ≤
      (Nat.digits 10 ((rats^[2 * N]) n)).length := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hstep : (Nat.digits 10 ((rats^[2 * (m + 1)]) n)).length ≤
          (Nat.digits 10 ((rats^[2 * m]) n)).length + 1 := by
        have heq : (rats^[2 * (m + 1)]) n = rats (rats ((rats^[2 * m]) n)) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply',
            Function.iterate_succ_apply']
        rw [heq]
        exact two_step_digit_bound _
      have hne := hno m hm
      omega
  obtain ⟨K, hK⟩ := he ((Nat.digits 10 ((rats^[2 * N]) n)).length + 1)
  have h1 := hK (max N K) (le_max_right N K)
  have h2 := hle (max N K) (le_max_left N K)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a164338_R3.H1 := by
  intro h1 h2 h3 n hn he
  obtain ⟨t, ht1, _, hmod⟩ := normalize_mod_nine_pos n
  have hnorm : 0 < (rats^[t]) n ∧ (Nat.digits 10 ((rats^[t]) n)).Pairwise (· ≥ ·) ∧
      ∀ d ∈ Nat.digits 10 ((rats^[t]) n), 0 < d := by
    cases t with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact rats_normal_of_pos _ (rats_iter_pos n m hn)
  have he' := escapes_shift n t he
  rcases hmod with h0 | h3' | h1'
  · exact False.elim (h1 _ hnorm.1 hnorm.2.1 hnorm.2.2 h0 he')
  · exact False.elim (h2 _ hnorm.1 hnorm.2.1 hnorm.2.2 h3' he')
  · exact boundedDeficit_of_shift n t (h3 _ hnorm.1 hnorm.2.1 hnorm.2.2 h1' he')

end OMA.R_oeis_a164338_R3_H1_R1
