import OMAReductions.R_oeis_a291712_R1

-- Reduction oeis-a291712.R1.H2.R2 of step oeis-a291712.R1.H2
-- Credit: @Rahpaka
-- Source: https://oeis.org/A291712

/-!
Keep just distinct positive x and y, discarding the original locations.
Number the remaining letters from zero. If there are at least y copies
of x at each parity of rank, then x has already sent y by the last
of these departures. The theorem works in both directions.
The two hypotheses specialize to x < y, as needed for reversing descents.

Indeed, the parity of the original index plus the number of previous visits
is constant for each symbol. At an x where the last y blocks the choice
of y, adding the two constants gives the parity of the projected rank.
All blocked visits thus lie in one class. In the other class, y different
departures cannot all have different positive successors below y.

The public prefix lemmas are from @Air-crypto's R1, crediting @CubeJerry.
Related work includes the marked arrivals in @treybeathard-jpg's R1.H2.R1
and the tail discrepancy in @AvPrince26's R2. Here both open conditions
are finite counts in the two-letter word and impose no asymptotic bounds.
-/

namespace OMA.R_oeis_a291712_R1_H2_R2

open OMA.S_oeis_a291712 OMA.R_oeis_a291712_R1 Finset
open scoped Classical

/-- Number of appearances strictly before j, when i is the last one. -/
lemma count_last {v i j : ℕ} (lt : i < j) (at_i : a (i+1) = v)
    (gap : ∀ k, i < k → k < j → a (k+1) ≠ v) :
    ((range j).filter (fun k => a (k+1) = v)).card =
      ((range i).filter (fun k => a (k+1) = v)).card + 1 := by
  have eq : (range j).filter (fun k => a (k+1) = v) =
      insert i ((range i).filter (fun k => a (k+1) = v)) := by
    ext t
    simp only [mem_filter, mem_range, mem_insert]
    rcases lt_trichotomy t i with h | h | h
    · simp [h, h.ne, h.trans lt]
    · subst t
      simp [lt, at_i]
    · exact iff_of_false (fun e => gap t h e.1 e.2)
        (fun e => e.elim (by omega) (fun f => (by omega : ¬ t < i) f.1))
  rw [eq, card_insert_of_notMem (by simp)]

/-- At visits to a symbol, position plus the number of its previous visits
has constant parity. The phase depends only on the first occurrence. -/
lemma rank_phase (v : ℕ) : ∃ p : ℕ, ∀ i : ℕ, a (i+1) = v →
    (i + ((range i).filter (fun k => a (k+1) = v)).card) % 2 = p := by
  by_cases seen : ∃ i, a (i+1) = v
  · refine ⟨Nat.find seen % 2, ?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let S := (range i).filter (fun k => a (k+1) = v)
      by_cases hS : S.Nonempty
      · let j := S.max' hS
        obtain ⟨hj, hv⟩ := mem_filter.mp (show j ∈ S from S.max'_mem hS)
        have lt := mem_range.mp hj
        have gap : ∀ k, j < k → k < i → a (k+1) ≠ v := by
          intro k h1 h2 hk
          exact (not_le.mpr h1) (S.le_max' k (mem_filter.mpr ⟨mem_range.mpr h2, hk⟩))
        have ph := alternate lt (hv.trans hi.symm) (by rw [hi]; exact gap)
        have prev := ih j lt hv
        rw [count_last lt hv gap]
        omega
      · have hmin := Nat.find_min' seen hi
        have he : Nat.find seen = i := by
          by_contra hn
          exact hS ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega : Nat.find seen < i),
            Nat.find_spec seen⟩⟩
        change (i + S.card) % 2 = _
        rw [not_nonempty_iff_eq_empty.mp hS, card_empty, he, add_zero]
  · exact ⟨0, fun i hi => False.elim (seen ⟨i, hi⟩)⟩

private lemma term_pos (n : ℕ) : 1 ≤ a (n+1) := by
  change 1 ≤ (tab (n+1)).getD n 0
  rw [tab_succ, List.getD_append_right _ _ _ _ (by simp), tab_length]
  rw [Nat.sub_self]
  exact (Nat.sInf_mem (ok_exists (tab n))).1

/-- An arbitrary set of y departures from a single row exhausts the
y-1 positive alternatives below y. -/
lemma large_exit (x y : ℕ) (hy : 1 ≤ y) (S : Finset ℕ) (h : y ≤ S.card)
    (hs : ∀ i ∈ S, a (i+1) = x) : ∃ i ∈ S, y ≤ a (i+1+1) := by
  by_contra! small
  have hcard : S.card ≤ (Ico 1 y).card := by
    apply card_le_card_of_injOn (fun i : ℕ => a (i+1+1))
    · intro i hi
      exact mem_Ico.mpr ⟨term_pos (i+1), small i hi⟩
    · intro i hi j hj he
      exact pair_injective (Prod.ext ((hs i hi).trans (hs j hj).symm) he)
  rw [Nat.card_Ico] at hcard
  omega

/-- Even zero-based ranks in the projection onto {x,y}. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 ≤ x → x < y → ∃ S : Finset ℕ, y ≤ S.card ∧
    ∀ i ∈ S, a (i+1) = x ∧
      (((range i).filter (fun k => a (k+1) = x)).card +
       ((range i).filter (fun k => a (k+1) = y)).card) % 2 = 0

/-- Odd zero-based ranks in the same projection. -/
def H2 : Prop :=
  ∀ x y : ℕ, 1 ≤ x → x < y → ∃ S : Finset ℕ, y ≤ S.card ∧
    ∀ i ∈ S, a (i+1) = x ∧
      (((range i).filter (fun k => a (k+1) = x)).card +
       ((range i).filter (fun k => a (k+1) = y)).card) % 2 = 1

/-- Finite certificate. The desired edge is present by the last selected
departure, including its successor. No information about later terms is used. -/
theorem finite_test (x y : ℕ) (pos : 1 ≤ y) (hne : x ≠ y) (S T : Finset ℕ)
    (s : y ≤ S.card) (t : y ≤ T.card)
    (even : ∀ i ∈ S, a (i+1) = x ∧
      (((range i).filter (fun k => a (k+1) = x)).card +
       ((range i).filter (fun k => a (k+1) = y)).card) % 2 = 0)
    (odd : ∀ i ∈ T, a (i+1) = x ∧
      (((range i).filter (fun k => a (k+1) = x)).card +
       ((range i).filter (fun k => a (k+1) = y)).card) % 2 = 1) :
    ∃ j, a (j+1) = x ∧ a (j+1+1) = y ∧ ∃ i ∈ S ∪ T, j ≤ i := by
  obtain ⟨px, hx⟩ := rank_phase x
  obtain ⟨py, hy⟩ := rank_phase y
  have pick : ∃ i ∈ S ∪ T, a (i+1) = x ∧ y ≤ a (i+1+1) ∧
      (((range i).filter (fun k => a (k+1) = x)).card +
       ((range i).filter (fun k => a (k+1) = y)).card) % 2 ≠ (px + py) % 2 := by
    by_cases e : (px + py) % 2 = 0
    · obtain ⟨i, hi, large⟩ := large_exit x y pos T t (fun k hk => (odd k hk).1)
      obtain ⟨xi, oi⟩ := odd i hi
      exact ⟨i, mem_union_right _ hi, xi, large, by omega⟩
    · obtain ⟨i, hi, large⟩ := large_exit x y pos S s (fun k hk => (even k hk).1)
      obtain ⟨xi, ei⟩ := even i hi
      exact ⟨i, mem_union_left _ hi, xi, large, by omega⟩
  obtain ⟨i, hi, xi, large, diff⟩ := pick
  by_cases prior : ∃ j, j < i ∧ a (j+1) = x ∧ a (j+1+1) = y
  · obtain ⟨j, lt, xj, yj⟩ := prior
    exact ⟨j, xj, yj, i, hi, lt.le⟩
  refine ⟨i, xi, le_antisymm (greedy pos ?_ ?_) large, i, hi, le_rfl⟩
  · intro j lt eq
    exact prior ⟨j, lt, (congrArg Prod.fst eq).trans xi, congrArg Prod.snd eq⟩
  · intro j le yj last
    have lt : j < i := lt_of_le_of_ne le (by
      rintro rfl
      exact hne (xi.symm.trans yj))
    have next := count_last lt yj (fun k l r => last k l r.le)
    have xp := hx i xi
    have yp := hy j yj
    intro blocked
    omega

theorem main : H1 → H2 → OMA.R_oeis_a291712_R1.H2 := by
  intro even odd i hi desc
  have pos : 1 ≤ a (i+1) := term_pos i
  obtain ⟨S, hs, he⟩ := even _ _ pos desc
  obtain ⟨T, ht, ho⟩ := odd _ _ pos desc
  obtain ⟨j, hj, hj', _⟩ :=
    finite_test _ _ (pos.trans desc.le) desc.ne S T hs ht he ho
  exact ⟨j+1, by omega, hj, hj'⟩

end OMA.R_oeis_a291712_R1_H2_R2
