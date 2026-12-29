import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose the first index past each threshold. Every skipped index has
a small incoming gap, and those gaps are distinct. This gives s n ≤ 2*n. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro a ha unique
  have unbounded (m : ℕ) : ∃ j, m < a j :=
    ⟨m+1, (Nat.lt_succ_self m).trans_le (ha.id_le (m+1))⟩
  let s : ℕ → ℕ := Nat.rec 0 (fun n j => Nat.find (unbounded (a j + (n+1))))
  have jump (n : ℕ) : a (s n) + (n+1) < a (s (n+1)) :=
    Nat.find_spec (unbounded (a (s n) + (n+1)))
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun n =>
    ha.lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) (jump n))
  refine ⟨s, hs, ?_, ?_⟩
  · let gap (j : ℕ) := a j - a (j-1)
    have cover (n j : ℕ) (hj : j < s n) :
        j ∈ (range n).image s ∨ (0 < j ∧ gap j ≤ n) := by
      induction n with
      | zero => exact (Nat.not_lt_zero j hj).elim
      | succ n ih =>
        rcases lt_trichotomy j (s n) with h | h | h
        · rcases ih h with hmem | ⟨hp, hg⟩
          · exact Or.inl (image_mono s (range_mono (Nat.le_succ n)) hmem)
          · exact Or.inr ⟨hp, hg.trans (Nat.le_succ n)⟩
        · exact Or.inl (mem_image.mpr ⟨n, mem_range.mpr (Nat.lt_succ_self n), h.symm⟩)
        · have upper : a j ≤ a (s n) + (n+1) :=
            le_of_not_gt (Nat.find_min (unbounded (a (s n) + (n+1))) hj)
          have lower := ha.monotone (show s n ≤ j-1 by omega)
          unfold gap
          omega
    intro n
    let skipped := (range (s n)).filter fun j => 0 < j ∧ gap j ≤ n
    have bound : skipped.card ≤ (Icc 1 n).card := by
      apply card_le_card_of_injOn gap
      · intro j hj
        obtain ⟨_, hp, hu⟩ := mem_filter.mp hj
        have h := ha (show j-1 < j by omega)
        exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt h, hu⟩
      · intro j hj l hl he
        have pj := (mem_filter.mp hj).2.1
        have pl := (mem_filter.mp hl).2.1
        exact unique (j-1) j (l-1) l (by omega) (by omega) he
    have sub : range (s n) ⊆ (range n).image s ∪ skipped := by
      intro j hj
      exact mem_union.mpr ((cover n j (mem_range.mp hj)).imp_right
        fun hg => mem_filter.mpr ⟨hj, hg⟩)
    have estimate := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le bound))
    rw [card_range, card_range, Nat.card_Icc] at estimate
    have density : s n ≤ 2 * n := by omega
    exact density.trans (by omega)
  · rintro (_ | n) hn
    · omega
    · exact jump n
