import OMAReductions.R_oeis_a269666_R1

open OMA.S_oeis_a269666

private lemma mersenne_three_or_ge_seven {m : ℕ} (hm : IsMersennePrime m) : m = 3 ∨ 7 ≤ m := by
  rcases hm with ⟨hp, k, rfl⟩
  by_cases hk3 : 3 ≤ k
  · right
    have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · norm_num at hp
    · norm_num at hp
    · exact Or.inl rfl

private lemma list_sum_ge_mul_three :
    ∀ l : List ℕ, (∀ m ∈ l, 3 ≤ m) → 3 * l.length ≤ l.sum
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.length_cons, List.sum_cons]
    have ha : 3 ≤ a := h a List.mem_cons_self
    have has : 3 * as.length ≤ as.sum :=
      list_sum_ge_mul_three as (fun m hm => h m (List.mem_cons_of_mem a hm))
    omega

private lemma list_all_three_sum :
    ∀ l : List ℕ, (∀ m ∈ l, m = 3) → l.sum = 3 * l.length
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.length_cons, List.sum_cons]
    rw [h a List.mem_cons_self, list_all_three_sum as (fun m hm => h m (List.mem_cons_of_mem a hm))]
    ring

private lemma list_with_seven_sum :
    ∀ l : List ℕ, (∀ m ∈ l, 3 ≤ m) → (∃ m ∈ l, 7 ≤ m) → 3 * l.length + 4 ≤ l.sum
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | a :: as, hall, ⟨w, hmem, hw7⟩ => by
    simp only [List.length_cons, List.sum_cons]
    have ha3 : 3 ≤ a := hall a List.mem_cons_self
    have has_all : ∀ m ∈ as, 3 ≤ m := fun m hm => hall m (List.mem_cons_of_mem a hm)
    rcases List.mem_cons.mp hmem with rfl | hmem_as
    · have hbase := list_sum_ge_mul_three as has_all
      omega
    · have hind := list_with_seven_sum as has_all ⟨w, hmem_as, hw7⟩
      omega

private lemma sum5_ge_19 {q : ℕ} (hq : q.Prime)
    (hl : ∃ l : List ℕ, l.length = 5 ∧ (∀ m ∈ l, IsMersennePrime m) ∧ l.sum = q) : 19 ≤ q := by
  rcases hl with ⟨l, hlen, hmers, rfl⟩
  have hall3 : ∀ m ∈ l, 3 ≤ m := by
    intro m hm
    rcases mersenne_three_or_ge_seven (hmers m hm) with rfl | h7 <;> omega
  by_cases hex7 : ∃ m ∈ l, 7 ≤ m
  · have hge := list_with_seven_sum l hall3 hex7
    omega
  · have hall_eq3 : ∀ m ∈ l, m = 3 := by
      intro m hm
      rcases mersenne_three_or_ge_seven (hmers m hm) with h3 | h7
      · exact h3
      · exact absurd ⟨m, hm, h7⟩ hex7
    have h15 : l.sum = 15 := by rw [list_all_three_sum l hall_eq3, hlen]
    rw [h15] at hq
    norm_num at hq

theorem OMA.solution : OMA.R_oeis_a269666_R1.H1 := by
  refine ⟨fun _ => mersenne_three_or_ge_seven, fun _ => sum5_ge_19, fun hfin => ?_⟩
  refine Set.Finite.subset ((Set.finite_singleton 19).union hfin) ?_
  rintro q ⟨hq, hl⟩
  have h19 : 19 ≤ q := sum5_ge_19 hq hl
  by_cases heq : q = 19
  · exact Or.inl heq
  · exact Or.inr ⟨by omega, hq, hl⟩
