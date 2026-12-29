import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset Filter OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1

private def Intervals (A : Finset ℕ) (N q k : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ N →
    q * k^2 * (A.filter fun x => a < x ∧ x ≤ b).card ≤ q * (b - a) + 4 * k^3

private lemma short_arc (A : Finset ℕ) (N L q k c r : ℕ) (hn : 0 < N)
    (hl : L ≤ N) (ha : A ⊆ Icc 1 N) (hi : Intervals A N q k) :
    q * k^2 * (∑ z ∈ A, ∑ i ∈ range L, if (c + z + i) % N = r then 1 else 0)
      ≤ q * L + 8 * k^3 := by
  let s := (N - c % N + r) % N
  have hs : s < N := Nat.mod_lt _ hn
  let a := s - L
  let b := min N (N + s - L)
  have hab : a ≤ s := Nat.sub_le _ _
  have hbn : b ≤ N := min_le_left _ _
  have hlen : s - a + (N - b) = L := by unfold a b; omega
  let S := A.filter fun x => a < x ∧ x ≤ s
  let T := A.filter fun x => b < x ∧ x ≤ N
  have cover (z : ℕ) (hz : z ∈ A) (i : ℕ) (h : i ∈ range L)
      (he : (c + z + i) % N = r) : z ∈ S ∪ T := by
    obtain ⟨hz1, hzN⟩ := mem_Icc.mp (ha hz)
    have hil := mem_range.mp h
    have hm : (z + i) % N = s := by
      unfold s
      rw [← he, Nat.add_mod_mod, Nat.add_assoc c z i, ← Nat.add_assoc,
        ← Nat.mod_add_mod (N - c % N + c) N (z + i)]
      have hh : (N - c % N + c) % N = 0 := by
        rw [← Nat.add_mod_mod (N - c % N) c N,
          Nat.sub_add_cancel (Nat.mod_lt c hn).le, Nat.mod_self]
      rw [hh, Nat.zero_add]
    by_cases hzi : z + i < N
    · rw [Nat.mod_eq_of_lt hzi] at hm
      exact mem_union_left _ (mem_filter.mpr ⟨hz, by unfold a; omega⟩)
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt hzi), Nat.mod_eq_of_lt (by omega)] at hm
      exact mem_union_right _ (mem_filter.mpr ⟨hz, by unfold b; omega⟩)
  have count : (∑ z ∈ A, ∑ i ∈ range L, if (c + z + i) % N = r then 1 else 0)
      ≤ (S ∪ T).card := by
    calc
      _ ≤ ∑ z ∈ A, if z ∈ S ∪ T then 1 else 0 := by
        refine sum_le_sum fun z hz => ?_
        rw [← card_filter]
        split_ifs with hu
        · apply card_le_one.mpr
          intro i hi j hj
          obtain ⟨hi, hei⟩ := mem_filter.mp hi
          obtain ⟨hj, hej⟩ := mem_filter.mp hj
          have e : i % N = j % N :=
            Nat.ModEq.add_left_cancel' (c+z) (hei.trans hej.symm)
          rwa [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hl),
            Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hl)] at e
        · apply le_of_eq
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          exact hu (cover z hz i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
      _ ≤ _ := by
        rw [← card_filter]
        exact card_le_card fun z hz => (mem_filter.mp hz).2
  refine (Nat.mul_le_mul_left (q*k^2) (count.trans (card_union_le S T))).trans ?_
  rw [Nat.mul_add]
  have htot := Nat.add_le_add (hi a s hab hs.le) (hi b N hbn le_rfl)
  unfold S T
  linarith only [htot, congrArg (fun z => q*z) hlen]

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1.H3 := by
  intro A N L q k hk hn hl ha hc hi r
  apply le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
  rw [← mul_assoc, mul_comm (k^2) q]
  simp only [card_filter]
  rw [sum_comm]
  simp only [sum_product]
  rw [mul_sum]
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, (q * L + 8 * k^3) := by
      apply sum_le_sum
      intro x hx
      rw [mul_sum]
      exact sum_le_sum fun y hy => short_arc A N L q k (x+y) r hn hl ha hi
    _ = _ := by simp only [sum_const, smul_eq_mul, hc]; ring
