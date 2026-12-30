import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Fill the added group in order of increasing edge cost per unit of mass. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ A p M K
  dsimp only
  intro hcut T R r hTR hzero hR hr hm
  let a (S : Finset B) := ∑ i ∈ S, A i
  let C (j : B) := ∑ i ∈ T, (p i j + p j i)
  let w (j : B) : ℚ := (C j : ℚ) / A j
  let b (S : Finset B) : ℚ := ∑ i ∈ S, (A i : ℚ) * w i
  have weighted (i : B) (hi : 0 < A i) : (A i : ℚ) * w i = C i := by
    have h : (A i : ℚ) ≠ 0 := by exact_mod_cast hi.ne'
    rw [mul_comm]
    exact div_mul_cancel₀ _ h
  have select (S : Finset B) (m : ℕ) (hS : 0 < a S) (hmS : m ≤ a S) :
      ∃ F j s, F ⊆ S ∧ (∀ i ∈ F, 0 < A i) ∧ j ∈ S ∧ j ∉ F ∧ 0 < A j ∧ s ≤ A j ∧ a F + s = m ∧
        (a S : ℚ) * (b F + (s : ℚ) * w j) ≤ (m : ℚ) * b S := by
    induction S using Finset.strongInductionOn generalizing m with
    | _ S ih =>
      let P := S.filter fun i => 0 < A i
      have hP : P.Nonempty := by
        by_contra he
        have hAZ : ∀ i ∈ S, A i = 0 := by
          intro i hi
          by_contra ha
          exact he ⟨i, mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero ha⟩⟩
        exact (Nat.ne_of_gt hS) (sum_eq_zero hAZ)
      obtain ⟨k, hkP, hkmin⟩ := exists_min_image P w hP
      obtain ⟨hk, hkpos⟩ := mem_filter.mp hkP
      have hmin (D : Finset B) (hD : D ⊆ S) : (a D : ℚ) * w k ≤ b D := by
        simp only [a, Nat.cast_sum, sum_mul, b]
        apply sum_le_sum
        intro i hi
        by_cases hai : 0 < A i
        · exact mul_le_mul_of_nonneg_left (hkmin i (mem_filter.mpr ⟨hD hi, hai⟩))
            (Nat.cast_nonneg _)
        · simp [Nat.eq_zero_of_not_pos hai]
      by_cases hmk : m ≤ A k
      · refine ⟨∅, k, m, empty_subset _, by simp, hk, notMem_empty _, hkpos, hmk, by simp [a], ?_⟩
        simpa [b, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hmin S Subset.rfl) (Nat.cast_nonneg m : (0 : ℚ) ≤ m)
      · let D := S.erase k
        let t := m - A k
        have ha : a D + A k = a S := sum_erase_add S A hk
        have hb : b D + (A k : ℚ) * w k = b S :=
          sum_erase_add S (fun i => (A i : ℚ) * w i) hk
        have ht : t + A k = m := by dsimp [t]; omega
        have htD : t ≤ a D := by omega
        have hD : 0 < a D := by omega
        obtain ⟨F, j, s, hFD, hFA, hjD, hjF, hjA, hsA, hmF, hcost⟩ :=
          ih D (erase_ssubset hk) t hD htD
        have hDj : j ≠ k := (mem_erase.mp hjD).1
        have hkF : k ∉ F := fun h => (mem_erase.mp (hFD h)).1 rfl
        refine ⟨insert k F, j, s, ?_, ?_, mem_of_mem_erase hjD, ?_, hjA, hsA, ?_, ?_⟩
        · exact insert_subset hk (hFD.trans (erase_subset _ _))
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact hkpos
          · exact hFA i hi
        · simp [hDj, hjF]
        · have hsum : a (insert k F) = A k + a F := sum_insert hkF
          omega
        let v : ℚ := b D / a D
        have hDq : (0 : ℚ) < a D := by exact_mod_cast hD
        have hv : v * (a D : ℚ) = b D := div_mul_cancel₀ _ hDq.ne'
        have hkv : w k ≤ v := (le_div_iff₀ hDq).2 (by
          rw [mul_comm]
          exact hmin D (erase_subset _ _))
        have hc : b F + (s : ℚ) * w j ≤ (t : ℚ) * v := by
          by_contra! hbad
          have hbad' := mul_lt_mul_of_pos_left hbad hDq
          rw [mul_left_comm, mul_comm (a D : ℚ) v, hv] at hbad'
          exact (not_lt_of_ge hcost) hbad'
        have hcastA : (a D : ℚ) + A k = a S := by exact_mod_cast ha
        have hcastM : (t : ℚ) + A k = m := by exact_mod_cast ht
        have hcastT : (t : ℚ) ≤ a D := by exact_mod_cast htD
        have hbF : b (insert k F) = (A k : ℚ) * w k + b F := sum_insert hkF
        rw [hbF, ← hcastA, ← hcastM, ← hb]
        calc
          _ ≤ ((a D : ℚ) + A k) * ((A k : ℚ) * w k + (t : ℚ) * v) := by
            rw [add_assoc]
            gcongr
          _ ≤ _ := by
            rw [← hv]
            have hgap := mul_nonneg (Nat.cast_nonneg (α := ℚ) (A k))
              (mul_nonneg (sub_nonneg.mpr hcastT) (sub_nonneg.mpr hkv))
            linarith only [show
                ((t : ℚ) + A k) * (v * (a D : ℚ) + (A k : ℚ) * w k) -
                  ((a D : ℚ) + A k) * ((A k : ℚ) * w k + (t : ℚ) * v) =
                (A k : ℚ) * (((a D : ℚ) - t) * (v - w k)) by ring, hgap]
  obtain ⟨F, j, s, hFR, hFA, hjR, hjF, hjA, hsA, hmass, hcost⟩ := select R r hR hr
  have hTF : Disjoint T F := hTR.mono_right hFR
  have hjT : j ∉ T := fun hj => disjoint_left.mp hTR hj hjR
  have hj : j ∉ T ∪ F := by simp [hjT, hjF]
  have hmass' : a (T ∪ F) + s = M := by
    have he : a (T ∪ F) = a T + a F := sum_union hTF
    change a T + r = M at hm
    omega
  have hb_le (D : Finset B) : b D ≤ ∑ i ∈ D, (C i : ℚ) := by
    apply sum_le_sum
    intro i _
    by_cases hi : 0 < A i
    · exact (weighted i hi).le
    · simp [Nat.eq_zero_of_not_pos hi]
  have hbF : b F = ∑ i ∈ F, (C i : ℚ) :=
    sum_congr rfl fun i hi => weighted i (hFA i hi)
  let Q := ∑ i ∈ T, ∑ l ∈ T, p i l
  have hQ : (∑ i ∈ T ∪ F, ∑ l ∈ T ∪ F, p i l) = Q + ∑ k ∈ F, C k := by
    rw [sum_union hTF]
    simp_rw [sum_union hTF, sum_add_distrib]
    have hff : (∑ i ∈ F, ∑ l ∈ F, p i l) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun l hl => hzero i (hFR hi) l (hFR hl)
    rw [hff, add_zero, add_assoc, sum_comm (s := T) (t := F), ← sum_add_distrib]
    simp only [Q, C, sum_add_distrib]
  have hC : (∑ i ∈ T ∪ F, (p i j + p j i)) = C j := by
    rw [sum_union hTF]
    have hz : (∑ i ∈ F, (p i j + p j i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [hzero i (hFR hi) j hjR, hzero j hjR i (hFR hi)]
    rw [hz, add_zero]
  have hstrict := hcut (T ∪ F) j s hj hjA hsA hmass'
  simp_rw [← mul_sum, sum_add_distrib, ← mul_sum] at hstrict
  rw [hQ, hC] at hstrict
  have hstrictQ : (A j : ℚ) * K <
      25 * ((A j : ℚ) * ((Q : ℚ) + ∑ k ∈ F, (C k : ℚ)) + (s : ℚ) * C j) := by
    exact_mod_cast hstrict
  have hAj : (0 : ℚ) < A j := by exact_mod_cast hjA
  have hsplit : (K : ℚ) < 25 * ((Q : ℚ) + (b F + (s : ℚ) * w j)) := by
    by_contra! hbad
    have hbad' := mul_le_mul_of_nonneg_left hbad hAj.le
    rw [hbF] at hbad'
    have hw := weighted j hjA
    rw [show (A j : ℚ) * (25 * ((Q : ℚ) + ((∑ k ∈ F, (C k : ℚ)) + (s : ℚ) * w j))) =
      25 * ((A j : ℚ) * ((Q : ℚ) + ∑ k ∈ F, (C k : ℚ)) + (s : ℚ) * C j) by
        rw [← hw]; ring] at hbad'
    exact (not_lt_of_ge hbad') hstrictQ
  have hRq : (0 : ℚ) < a R := by exact_mod_cast hR
  have hbound : (a R : ℚ) * K <
      25 * ((a R : ℚ) * Q + (r : ℚ) * ∑ i ∈ R, (C i : ℚ)) := calc
    _ < (a R : ℚ) * (25 * ((Q : ℚ) + (b F + (s : ℚ) * w j))) :=
      mul_lt_mul_of_pos_left hsplit hRq
    _ = 25 * ((a R : ℚ) * Q + (a R : ℚ) * (b F + (s : ℚ) * w j)) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl
          (hcost.trans (mul_le_mul_of_nonneg_left (hb_le R) (Nat.cast_nonneg _))))
        (by norm_num)
  exact_mod_cast hbound
