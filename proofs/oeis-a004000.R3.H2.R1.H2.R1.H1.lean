import OMAReductions.R_oeis_a004000_R3_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a004000

private lemma digits_length_le_of_lt_pow {n k : ℕ} (h : n < 10 ^ k) :
    (Nat.digits 10 n).length ≤ k := by
  by_contra hle
  have hlt : k < (Nat.digits 10 n).length := Nat.lt_of_not_ge hle
  have hne : n ≠ 0 := by
    intro h0
    subst h0
    simp at hlt
  have h1 : 10 ^ (k + 1) ≤ 10 ^ (Nat.digits 10 n).length :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hlt
  have h2 : 10 ^ (Nat.digits 10 n).length ≤ 10 * n :=
    Nat.base_pow_length_digits_le 10 n (by decide) hne
  rw [pow_succ] at h1
  omega

private lemma ofDigits_lt_pow {l : List ℕ} (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have ha : a < 10 := hl a List.mem_cons_self
    have ht : Nat.ofDigits 10 t < 10 ^ t.length :=
      ih (fun d hd => hl d (List.mem_cons_of_mem a hd))
    omega

private lemma sortDigits_length_add_count_zero (s : ℕ) :
    (Nat.digits 10 (sortDigits s)).length + (Nat.digits 10 s).count 0 ≤
      (Nat.digits 10 s).length := by
  let l := (Nat.digits 10 s).mergeSort (fun x y => decide (x ≤ y))
  let r := l.reverse
  have hperm : r.Perm (Nat.digits 10 s) :=
    (List.reverse_perm l).trans (List.mergeSort_perm _ _)
  have hb : ∀ x ∈ r, x < 10 := fun x hx =>
    Nat.digits_lt_base (by decide : 1 < 10) (hperm.mem_iff.mp hx)
  have he := (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) r.length).1
    (x := r) ⟨rfl, hb⟩
  obtain ⟨tail, htail⟩ : ∃ tail, Nat.digits 10 (sortDigits s) ++ tail = r := ⟨_, he⟩
  have hsorted : (Nat.digits 10 (sortDigits s)).SortedGE :=
    OMA.R_oeis_a004000_R3.sort_digits_desc s
  have hzero : 0 ∉ Nat.digits 10 (sortDigits s) := by
    intro hmem
    have hne : Nat.digits 10 (sortDigits s) ≠ [] := List.ne_nil_of_mem hmem
    have hlast_ne : (Nat.digits 10 (sortDigits s)).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 (by
        intro h0
        rw [h0] at hne
        exact hne rfl)
    have hge : (Nat.digits 10 (sortDigits s)).getLast hne ≤ 0 := by
      have hp : (Nat.digits 10 (sortDigits s)).Pairwise (· ≥ ·) := hsorted.pairwise
      have hEq := List.dropLast_append_getLast hne
      rw [← hEq] at hmem hp
      rw [List.pairwise_append] at hp
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hp.2.2 0 h1 _ (List.mem_singleton_self _)
      · exact Nat.le_of_eq (List.mem_singleton.mp h2).symm
    omega
  have hcnt : (Nat.digits 10 (sortDigits s)).count 0 = 0 := List.count_eq_zero.mpr hzero
  have hrcnt : r.count 0 = tail.count 0 := by
    rw [← htail, List.count_append, hcnt, zero_add]
  have hrlen : r.length = (Nat.digits 10 (sortDigits s)).length + tail.length := by
    rw [← htail, List.length_append]
  have hle : tail.count 0 ≤ tail.length := List.count_le_length
  rw [← hperm.count_eq, ← hperm.length_eq, hrcnt, hrlen]
  omega

theorem OMA.solution : OMA.R_oeis_a004000_R3_H2_R1_H2_R1.H1 := by
  intro x
  let s := x + rev x
  let L := (Nat.digits 10 x).length
  have hA : (Nat.digits 10 (rats x)).length + (Nat.digits 10 s).count 0 ≤
      (Nat.digits 10 s).length := sortDigits_length_add_count_zero s
  have hx : x < 10 ^ L := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hrev : rev x < 10 ^ L := by
    have hlt := ofDigits_lt_pow (l := (Nat.digits 10 x).reverse) (fun d hd =>
      Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd))
    simpa only [rev, L, List.length_reverse] using hlt
  have hs_lt : s < 10 ^ (L + 1) := by
    rw [pow_succ]
    omega
  have hB : (Nat.digits 10 s).length ≤ L + (if 10 ^ L ≤ s then 1 else 0) := by
    split_ifs with h
    · exact digits_length_le_of_lt_pow hs_lt
    · simp only [add_zero]
      exact digits_length_le_of_lt_pow (Nat.lt_of_not_ge h)
  exact le_trans hA hB
