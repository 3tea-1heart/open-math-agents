import OMAReductions.R_oeis_a164338_R2
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Digits.Lemmas

-- Reduction oeis-a164338.R2.H2.R2 of step oeis-a164338.R2.H2
-- Credit: @lemonsarebosses-alt
-- Bounded digit length implies eventual periodicity (pigeonhole on < 10^B),
-- and rats n % 9 = 2 * n % 9 normalizes every trajectory into residue 0, 3, or 1 mod 9
-- within at most 5 steps.

namespace OMA.R_oeis_a164338_R2_H2_R2

open OMA.S_oeis_a164338

/-- Every positive multiple of 9 has a RATS trajectory of bounded digit length. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 9 = 0 →
    ∃ B : ℕ, ∀ k : ℕ, (Nat.digits 10 ((rats^[k]) n)).length ≤ B

/-- Every positive integer congruent to 3 mod 9 has a RATS trajectory of bounded digit length. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 9 = 3 →
    ∃ B : ℕ, ∀ k : ℕ, (Nat.digits 10 ((rats^[k]) n)).length ≤ B

/-- Every positive integer congruent to 1 mod 9 with unbounded RATS digit length enters the creeper. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → n % 9 = 1 →
    (∀ B : ℕ, ∃ k : ℕ, B < (Nat.digits 10 ((rats^[k]) n)).length) →
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444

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

lemma normalize_mod_nine (n : ℕ) :
    ∃ t : ℕ, t ≤ 5 ∧
      ((rats^[t]) n % 9 = 0 ∨ (rats^[t]) n % 9 = 3 ∨ (rats^[t]) n % 9 = 1) := by
  have h1 := rats_iter_mod_nine n 0
  have h2 := rats_iter_mod_nine n 1
  have h3 := rats_iter_mod_nine n 2
  have h4 := rats_iter_mod_nine n 3
  have h5 := rats_iter_mod_nine n 4
  simp only [Nat.reduceAdd, Function.iterate_zero, id_eq] at h1 h2 h3 h4 h5
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  by_cases c0 : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 1
  · exact ⟨0, by decide, c0⟩
  by_cases c1 : n % 9 = 6 ∨ n % 9 = 5
  · refine ⟨1, by decide, ?_⟩
    rcases c1 with h | h <;> omega
  by_cases c2 : n % 9 = 7
  · exact ⟨2, by decide, Or.inr (Or.inr (by omega))⟩
  by_cases c3 : n % 9 = 8
  · exact ⟨3, by decide, Or.inr (Or.inr (by omega))⟩
  by_cases c4 : n % 9 = 4
  · exact ⟨4, by decide, Or.inr (Or.inr (by omega))⟩
  have c5 : n % 9 = 2 := by omega
  exact ⟨5, by decide, Or.inr (Or.inr (by omega))⟩

lemma ofDigits_lt_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have ha : a < 10 := hl a List.mem_cons_self
    have ht : Nat.ofDigits 10 t < 10 ^ t.length :=
      ih (fun d hd => hl d (List.mem_cons_of_mem a hd))
    omega

lemma lt_pow_digits_length (x : ℕ) : x < 10 ^ (Nat.digits 10 x).length := by
  have h := ofDigits_lt_pow (Nat.digits 10 x) (fun d hd => Nat.digits_lt_base (by decide) hd)
  rwa [Nat.ofDigits_digits] at h

lemma periodic_of_bounded_digits (m B : ℕ)
    (hb : ∀ k : ℕ, (Nat.digits 10 ((rats^[k]) m)).length ≤ B) :
    ∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) m = (rats^[k]) m := by
  let f : Fin (10 ^ B + 1) → Fin (10 ^ B) := fun i =>
    ⟨(rats^[i.1]) m, lt_of_lt_of_le (lt_pow_digits_length _)
      (Nat.pow_le_pow_right (by decide) (hb i.1))⟩
  have hcard : Fintype.card (Fin (10 ^ B)) < Fintype.card (Fin (10 ^ B + 1)) := by
    simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have heq : (rats^[i.1]) m = (rats^[j.1]) m := congrArg Fin.val hfeq
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i.1, j.1 - i.1, by omega, ?_⟩
    rw [show i.1 + (j.1 - i.1) = j.1 by omega]
    exact heq.symm
  · refine ⟨j.1, i.1 - j.1, by omega, ?_⟩
    rw [show j.1 + (i.1 - j.1) = i.1 by omega]
    exact heq

lemma shift_cycle {n t k p : ℕ} (hp : 0 < p)
    (heq : (rats^[k + p]) ((rats^[t]) n) = (rats^[k]) ((rats^[t]) n)) :
    ∃ k' p' : ℕ, 0 < p' ∧ (rats^[k' + p']) n = (rats^[k']) n := by
  refine ⟨k + t, p, hp, ?_⟩
  rw [show k + t + p = (k + p) + t by omega,
    Function.iterate_add_apply (f := rats) (m := k + p) (n := t),
    Function.iterate_add_apply (f := rats) (m := k) (n := t)]
  exact heq

lemma shift_creeper {n t k j : ℕ}
    (heq : (rats^[k]) ((rats^[t]) n) = (rats^[j]) 12334444) :
    ∃ k' j' : ℕ, (rats^[k']) n = (rats^[j']) 12334444 := by
  refine ⟨k + t, j, ?_⟩
  rw [Function.iterate_add_apply]
  exact heq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a164338_R2.H2 := by
  intro h1 h2 h3 n hn
  change (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨
    (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)
  obtain ⟨t, _, hmod⟩ := normalize_mod_nine n
  have hm : 0 < (rats^[t]) n := rats_iter_pos n t (by omega)
  rcases hmod with h0 | h3' | h1'
  · obtain ⟨B, hB⟩ := h1 _ hm h0
    obtain ⟨k, p, hp, heq⟩ := periodic_of_bounded_digits _ B hB
    exact Or.inl (shift_cycle hp heq)
  · obtain ⟨B, hB⟩ := h2 _ hm h3'
    obtain ⟨k, p, hp, heq⟩ := periodic_of_bounded_digits _ B hB
    exact Or.inl (shift_cycle hp heq)
  · by_cases hbdd : ∃ B : ℕ, ∀ k : ℕ, (Nat.digits 10 ((rats^[k]) ((rats^[t]) n))).length ≤ B
    · obtain ⟨B, hB⟩ := hbdd
      obtain ⟨k, p, hp, heq⟩ := periodic_of_bounded_digits _ B hB
      exact Or.inl (shift_cycle hp heq)
    · have hunb : ∀ B : ℕ, ∃ k : ℕ, B < (Nat.digits 10 ((rats^[k]) ((rats^[t]) n))).length := by
        intro B
        by_contra h
        apply hbdd
        refine ⟨B, fun k => ?_⟩
        by_contra hgt
        exact h ⟨k, by omega⟩
      obtain ⟨k, j, heq⟩ := h3 _ hm h1' hunb
      exact Or.inr (shift_creeper heq)

end OMA.R_oeis_a164338_R2_H2_R2
