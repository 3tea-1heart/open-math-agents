import OMAReductions.R_oeis_a004000_R3_H1_R1
open Nat

/-!
Check monotone lists of nonzero decimal digits recursively, without constructing
the intervening natural numbers. The accepted orbits reach one of four checked
periodic points. Insertion sort supplies a kernel-computable RATS step.
-/

namespace A004000Cycles

open OMA.S_oeis_a004000

private def step (m : ℕ) : ℕ :=
  ofDigits 10 ((Nat.digits 10 (m + rev m)).insertionSort (· ≤ ·)).reverse

private theorem step_eq : step = rats := by
  funext m
  unfold step rats sortDigits
  rw [List.mergeSort_eq_insertionSort]

private def anchor (m : ℕ) : Bool := decide (m = 0 ∨ m = 117 ∨ m = 111177 ∨ m = 1111113)

private theorem anchor_period {m : ℕ} (h : anchor m = true) :
    ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m := by
  have ho : m = 0 ∨ m = 117 ∨ m = 111177 ∨ m = 1111113 := of_decide_eq_true h
  rw [← step_eq]
  rcases ho with rfl | rfl | rfl | rfl
  exacts [⟨0, 1, by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩, ⟨0, 3, by decide, by decide⟩]

private def hit : ℕ → ℕ → Bool
  | 0, m => anchor m
  | fuel + 1, m => anchor m || hit fuel (step m)

private theorem hit_sound {fuel m : ℕ} (h : hit fuel m = true) :
    ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m := by
  induction fuel generalizing m with
  | zero => exact anchor_period h
  | succ fuel ih =>
    simp only [hit, Bool.or_eq_true] at h
    rcases h with ha | hs
    · exact anchor_period ha
    · obtain ⟨i, p, hp, he⟩ := ih hs
      exact OMA.R_oeis_a004000_R3.lift_repeat m 1 1 i p (by decide) hp
        (by simpa only [Function.iterate_one, step_eq] using he)

private def wordsCheck (test : List ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => test []
  | n + 1, hi => (List.range hi).all fun d =>
    wordsCheck (fun tail => test ((d + 1) :: tail)) n (d + 1)

private theorem wordsCheck_sound {l : List ℕ} {hi : ℕ} {test : List ℕ → Bool}
    (hs : l.SortedGE) (hd : ∀ x ∈ l, 0 < x ∧ x ≤ hi)
    (hc : wordsCheck test l.length hi = true) : test l = true := by
  induction l generalizing hi test with
  | nil => exact hc
  | cons d l ih =>
    have hpair := List.pairwise_cons.1 hs.pairwise
    have hdi := hd d (by simp)
    have he : d - 1 + 1 = d := by omega
    simp only [List.length_cons, wordsCheck, List.all_eq_true] at hc
    have hn := hc (d - 1) (List.mem_range.2 (by omega))
    rw [he] at hn
    exact ih hpair.2.sortedGE
      (fun x hx => ⟨(hd x (List.mem_cons_of_mem _ hx)).1, hpair.1 x hx⟩) hn

private def checkWord (l : List ℕ) : Bool :=
  if l.sum % 9 = 0 then hit 24 (ofDigits 10 l) else true



theorem ckd1 (ν0 ν1 ν2 : _) (h : wordsCheck (fun l => checkWord (ν0 :: l)) ν1 ν2 = true := by decide +kernel) :
    wordsCheck (fun l => checkWord (ν0 :: l)) ν1 ν2 = true := h

set_option maxRecDepth 24000 in
section
set_option maxHeartbeats 8000000 in
section
private def block_0_1 := ckd1 1 0 1


private def block_0_2 := ckd1 2 0 2


private def block_0_3 := ckd1 3 0 3


private def block_0_4 := ckd1 4 0 4


private def block_0_5 := ckd1 5 0 5


private def block_0_6 := ckd1 6 0 6


private def block_0_7 := ckd1 7 0 7


private def block_0_8 := ckd1 8 0 8


private def block_0_9 := ckd1 9 0 9


private def block_1_1 := ckd1 1 1 1


private def block_1_2 := ckd1 2 1 2


private def block_1_3 := ckd1 3 1 3


private def block_1_4 := ckd1 4 1 4


private def block_1_5 := ckd1 5 1 5


private def block_1_6 := ckd1 6 1 6


private def block_1_7 := ckd1 7 1 7


private def block_1_8 := ckd1 8 1 8


private def block_1_9 := ckd1 9 1 9


private def block_2_1 := ckd1 1 2 1


private def block_2_2 := ckd1 2 2 2


private def block_2_3 := ckd1 3 2 3


private def block_2_4 := ckd1 4 2 4


private def block_2_5 := ckd1 5 2 5


private def block_2_6 := ckd1 6 2 6


private def block_2_7 := ckd1 7 2 7


private def block_2_8 := ckd1 8 2 8


private def block_2_9 := ckd1 9 2 9


private def block_3_1 := ckd1 1 3 1


private def block_3_2 := ckd1 2 3 2


private def block_3_3 := ckd1 3 3 3


private def block_3_4 := ckd1 4 3 4


private def block_3_5 := ckd1 5 3 5


private def block_3_6 := ckd1 6 3 6


private def block_3_7 := ckd1 7 3 7


private def block_3_8 := ckd1 8 3 8


private def block_3_9 := ckd1 9 3 9


private def block_4_1 := ckd1 1 4 1


private def block_4_2 := ckd1 2 4 2


private def block_4_3 := ckd1 3 4 3


private def block_4_4 := ckd1 4 4 4


private def block_4_5 := ckd1 5 4 5


private def block_4_6 := ckd1 6 4 6


private def block_4_7 := ckd1 7 4 7


private def block_4_8 := ckd1 8 4 8


private def block_4_9 := ckd1 9 4 9
end
end


private theorem blocks {n d : ℕ} (hn : n ≤ 4) (hd : 0 < d) (hd9 : d ≤ 9) :
    wordsCheck (fun l => checkWord (d :: l)) n d = true := by
  interval_cases n <;> interval_cases d
  exacts [block_0_1, block_0_2, block_0_3, block_0_4, block_0_5, block_0_6, block_0_7, block_0_8, block_0_9, block_1_1, block_1_2, block_1_3, block_1_4, block_1_5, block_1_6, block_1_7, block_1_8, block_1_9, block_2_1, block_2_2, block_2_3, block_2_4, block_2_5, block_2_6, block_2_7, block_2_8, block_2_9, block_3_1, block_3_2, block_3_3, block_3_4, block_3_5, block_3_6, block_3_7, block_3_8, block_3_9, block_4_1, block_4_2, block_4_3, block_4_4, block_4_5, block_4_6, block_4_7, block_4_8, block_4_9]


theorem finite : OMA.R_oeis_a004000_R3_H1_R1.H1 := by
  intro m hsort hmod hlen
  by_cases hm : m = 0
  · subst m
    exact anchor_period (m := 0) (by decide)
  have hnonempty : Nat.digits 10 m ≠ [] := digits_ne_nil_iff_ne_zero.2 hm
  have hpos (d : ℕ) (hd : d ∈ Nat.digits 10 m) : 0 < d :=
    (Nat.pos_of_ne_zero (getLast_digit_ne_zero 10 hm)).trans_le
      (hsort.pairwise.rel_getLast hd)
  obtain ⟨d, l, he⟩ := List.exists_cons_of_ne_nil hnonempty
  have hd : d ∈ Nat.digits 10 m := by rw [he]; simp
  have hmax : d ≤ 9 := le_of_lt_succ (digits_lt_base (by decide) hd)
  have hsize : l.length ≤ 4 := by rw [he] at hlen; simp only [List.length_cons] at hlen; omega
  have hpair := List.pairwise_cons.1 ((he ▸ hsort : (d :: l).SortedGE).pairwise)
  have hbound (x : ℕ) (hx : x ∈ l) : 0 < x ∧ x ≤ d :=
    ⟨hpos x (by rw [he]; exact List.mem_cons_of_mem d hx), hpair.1 x hx⟩
  have hc : checkWord (d :: l) = true :=
    wordsCheck_sound (l := l) (hi := d) (test := fun tail => checkWord (d :: tail))
      hpair.2.sortedGE hbound (blocks hsize (hpos d hd) hmax)
  have hm' : ofDigits 10 (d :: l) = m := by rw [← he, ofDigits_digits]
  have hsum : (d :: l).sum % 9 = 0 := by
    have hnine := modEq_nine_digits_sum m
    change m % 9 = (Nat.digits 10 m).sum % 9 at hnine
    rw [← he, ← hnine, hmod]
  unfold checkWord at hc
  rw [if_pos hsum, hm'] at hc
  exact hit_sound hc

end A004000Cycles

theorem OMA.solution : OMA.R_oeis_a004000_R3_H1_R1.H1 := A004000Cycles.finite
