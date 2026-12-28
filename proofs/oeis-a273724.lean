import OMAStatements.S_oeis_a273724
import Mathlib

/-!
Credit: @ivillar
Proof: chords from i and from j = 3i mod n coincide (for i /= j) exactly when 9i == i and 9j == j
(mod n); keeping the smaller point of each such pair gives a set R of representatives on which
the chord map is injective. R is all of 0..n-1 minus an explicit set of 1, 2, 3 or 5 points
(depending on n mod 8), found by writing 3i = qn + u, 9i = q9 n + v with q < 3, q9 < 9.
-/

namespace OMAA273724Helpers

open OMA.S_oeis_a273724 Finset

/-- One representative for each chord: drop `i` when `i = 3j mod n` for a smaller `j` with the
same chord. -/
def R (n : ℕ) : Finset ℕ :=
  (range n).filter fun i => 3 * i % n ≠ i ∧ ¬ (9 * i % n = i ∧ 3 * i % n < i)

theorem mod9 (n i : ℕ) : 3 * (3 * i % n) % n = 9 * i % n := by
  rw [show 9 * i = 3 * (3 * i) by ring, Nat.mul_mod 3 (3 * i % n), Nat.mod_mod, ← Nat.mul_mod]

theorem card_eq (n : ℕ) : a n = #(R n) := by
  unfold a chords
  have himg : ((range n).filter fun i => 3 * i % n ≠ i).image (fun i => s(i, 3 * i % n)) =
      (R n).image (fun i => s(i, 3 * i % n)) := by
    apply subset_antisymm
    · intro c hc
      rw [mem_image] at hc ⊢
      obtain ⟨i, hi, rfl⟩ := hc
      rw [mem_filter, mem_range] at hi
      have hn : 0 < n := by omega
      have hl := Nat.mod_lt (3 * i) hn
      by_cases h : 9 * i % n = i ∧ 3 * i % n < i
      · refine ⟨3 * i % n, ?_, ?_⟩
        · rw [R, mem_filter, mem_range, mod9]
          refine ⟨hl, by omega, by omega⟩
        · rw [mod9, h.1, Sym2.eq_swap]
      · exact ⟨i, by rw [R, mem_filter, mem_range]; exact ⟨hi.1, hi.2, h⟩, rfl⟩
    · apply image_subset_image
      intro i hi
      rw [R, mem_filter] at hi
      rw [mem_filter]
      exact ⟨hi.1, hi.2.1⟩
  rw [himg, card_image_of_injOn]
  intro i hi j hj hij
  rw [mem_coe, R, mem_filter] at hi hj
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have e1 : 9 * i % n = i := by rw [← mod9, h2, ← h1]
    have e2 : 9 * j % n = j := by rw [← mod9, ← h1, h2]
    have := hi.2.2
    have := hj.2.2
    rw [e1, h2] at hi
    rw [e2, ← h1] at hj
    omega

theorem count (n : ℕ) (l : List ℕ) (hl : l.Nodup) (hX : ∀ x ∈ l, x < n)
    (h : ∀ i < n, ∀ x < 3, ∀ y < 9, n * x + 3 * i % n = 3 * i → n * y + 9 * i % n = 9 * i →
      3 * i % n < n → 9 * i % n < n → ((3 * i % n ≠ i ∧ ¬ (9 * i % n = i ∧ 3 * i % n < i)) ↔ i ∉ l)) :
    #(R n) = n - l.length := by
  have e : R n = range n \ l.toFinset := by
    ext i
    rw [R, mem_filter, mem_sdiff, mem_range, List.mem_toFinset]
    exact and_congr_right fun hi => h i hi _ (Nat.div_lt_of_lt_mul (by omega)) _
      (Nat.div_lt_of_lt_mul (by omega)) (Nat.div_add_mod ..) (Nat.div_add_mod ..)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [e, card_sdiff_of_subset (fun x hx => mem_range.2 (hX x (List.mem_toFinset.1 hx))),
    card_range, List.toFinset_card_of_nodup hl]

theorem cOdd (m : ℕ) : #(R (2 * m + 1)) = 2 * m := by
  rw [count _ [0]] <;> simp <;> first | omega | intro i _ x _ y _ <;> interval_cases x <;> interval_cases y <;> omega

theorem c2 (m : ℕ) : #(R (8 * m + 2)) = 8 * m := by
  rw [count _ [0, 4 * m + 1]] <;> simp <;> first | omega | intro i _ x _ y _ <;> interval_cases x <;> interval_cases y <;> omega

theorem c6 (m : ℕ) : #(R (8 * m + 6)) = 8 * m + 4 := by
  rw [count _ [0, 4 * m + 3]] <;> simp <;> first | omega | intro i _ x _ y _ <;> interval_cases x <;> interval_cases y <;> omega

theorem c4 (m : ℕ) : #(R (8 * m + 4)) = 8 * m + 1 := by
  rw [count _ [0, 4 * m + 2, 6 * m + 3]] <;> simp <;> first | omega | intro i _ x _ y _ <;> interval_cases x <;> interval_cases y <;> omega

theorem c0 (m : ℕ) : #(R (8 * m + 8)) = 8 * m + 3 := by
  rw [count _ [0, 4 * m + 4, 3 * m + 3, 6 * m + 6, 7 * m + 7]] <;> simp <;>
    first | omega | intro i _ x _ y _ <;> interval_cases x <;> interval_cases y <;> omega

theorem closed (n : ℕ) (hn : 0 < n) : (a n : ℤ) = n - (if n % 2 = 1 then 1
    else if n % 8 = 2 ∨ n % 8 = 6 then 2 else if n % 8 = 4 then 3 else 5) := by
  rw [card_eq]
  by_cases odd : n % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [cOdd, if_pos odd]
    omega
  rw [if_neg odd]
  obtain ⟨m, hm⟩ : ∃ m, n = 8 * m + 2 ∨ n = 8 * m + 4 ∨ n = 8 * m + 6 ∨ n = 8 * m + 8 :=
    ⟨(n - 1) / 8, by omega⟩
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp only [c2, c4, c6, c0] <;> split_ifs <;> omega

end OMAA273724Helpers

open OMAA273724Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a273724.main := by
  refine ⟨closed, fun n hn => ?_⟩
  rw [closed n (by omega), closed (n - 1) (by omega), closed (n - 8) (by omega),
    closed (n - 9) (by omega), show (n - 8) % 8 = n % 8 by omega,
    show (n - 9) % 8 = (n - 1) % 8 by omega, show (n - 8) % 2 = n % 2 by omega,
    show (n - 9) % 2 = (n - 1) % 2 by omega]
  omega
