import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Trim surplus quota, then cancel the factors for all classes except the pivot. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro q T m A
  dsimp only
  let cost (k : Fin 4 → ℕ) := ∑ i, ∑ j, A i j *
    ∏ t, if i = t ∨ j = t then k t else max 1 (m t)
  let target := T * (∏ i, max 1 (m i))
  have cancel (F : Finset (Fin 4)) (p : Fin 4) (r : ℕ) (hp : p ∉ F)
      (hpos : ∀ i ∈ F, 0 < m i) :
      let k (i : Fin 4) := if i = p then r else if i ∈ F then m i else 0
      T * max 1 (m p) ≤ ∑ i ∈ insert p F, ∑ j ∈ insert p F, A i j *
        (if i = p ∨ j = p then r else max 1 (m p)) ↔ target ≤ cost k := by
    dsimp only
    let C := ∏ t ∈ Finset.univ.erase p, max 1 (m t)
    let M := insert p F
    let W (i j : Fin 4) := A i j * (if i = p ∨ j = p then r else max 1 (m p))
    have hC : 0 < C := Finset.prod_pos fun t _ => by omega
    have htarget : target = (T * max 1 (m p)) * C := by
      unfold target C
      rw [mul_assoc, Finset.mul_prod_erase _ (fun i => max 1 (m i)) (Finset.mem_univ p)]
    have hcost : cost (fun i => if i = p then r else if i ∈ F then m i else 0) =
        (∑ i ∈ M, ∑ j ∈ M, W i j) * C := by
      let k (i : Fin 4) := if i = p then r else if i ∈ F then m i else 0
      let P (i j : Fin 4) := ∏ t, if i = t ∨ j = t then k t else max 1 (m t)
      have hin (i j : Fin 4) (hi : i ∈ M) (hj : j ∈ M) :
          A i j * P i j = W i j * C := by
        have hfactor (t : Fin 4) (ht : t ∈ Finset.univ.erase p) :
            (if i = t ∨ j = t then k t else max 1 (m t)) = max 1 (m t) := by
          have hne := (Finset.mem_erase.mp ht).1
          split
          · rename_i he
            have htF : t ∈ F := by
              rcases he with rfl | rfl
              · exact (Finset.mem_insert.mp hi).resolve_left hne
              · exact (Finset.mem_insert.mp hj).resolve_left hne
            simp [k, hne, htF, max_eq_right (Nat.succ_le_of_lt (hpos t htF))]
          · rfl
        have hprod :
            (∏ t ∈ Finset.univ.erase p, if i = t ∨ j = t then k t else max 1 (m t)) = C :=
          Finset.prod_congr rfl hfactor
        unfold P W
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), hprod]
        simp only [k, if_pos rfl, mul_assoc]
      have hout (i j : Fin 4) (hij : i ∉ M ∨ j ∉ M) : A i j * P i j = 0 := by
        have zero (t : Fin 4) (ht : t ∉ M) : k t = 0 := by
          have h := not_or.mp (fun h => ht (Finset.mem_insert.mpr h))
          simp [k, h.1, h.2]
        have hpzero : P i j = 0 := by
          rcases hij with hi | hj
          · apply Finset.prod_eq_zero (Finset.mem_univ i)
            simpa only [true_or, if_true] using zero i hi
          · apply Finset.prod_eq_zero (Finset.mem_univ j)
            simpa only [or_true, if_true] using zero j hj
        rw [hpzero, mul_zero]
      change (∑ i, ∑ j, A i j * P i j) = _
      rw [← Finset.sum_subset (Finset.subset_univ M)
        (f := fun i => ∑ j, A i j * P i j)
        (fun i _ hi => Finset.sum_eq_zero fun j _ => hout i j (Or.inl hi))]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_subset (Finset.subset_univ M)
        (f := fun j => A i j * P i j) (fun j _ hj => hout i j (Or.inr hj))]
      exact Finset.sum_congr rfl fun j hj => hin i j hi hj
    rw [htarget, hcost]
    exact ⟨fun h => Nat.mul_le_mul_right C h, fun h => Nat.le_of_mul_le_mul_right h hC⟩
  have pickPivot (k : Fin 4 → ℕ)
      (h : ∀ i j, (0 < k i ∧ k i < m i) → (0 < k j ∧ k j < m j) → i = j) :
      ∃ p, ∀ i, i ≠ p → ¬ (0 < k i ∧ k i < m i) := by
    by_cases hex : ∃ i, 0 < k i ∧ k i < m i
    · obtain ⟨p, hp⟩ := hex
      exact ⟨p, fun i hi hki => hi (h i p hki hp)⟩
    · exact ⟨0, fun i _ hi => hex ⟨i, hi⟩⟩
  have exactSum (F : Finset (Fin 4)) (p : Fin 4) (r : ℕ) (hp : p ∉ F) :
      (∑ i : Fin 4, if i = p then r else if i ∈ F then m i else 0) = (∑ i ∈ F, m i) + r := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), if_pos rfl]
    congr 1
    have hfilter : ((Finset.univ.erase p).filter (· ∈ F)) = F := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact and_iff_right_of_imp (fun hi he => hp (he ▸ hi))
    conv_rhs => rw [← hfilter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  constructor
  · intro bound
    have exactBound (k : Fin 4 → ℕ) (hq : (∑ i, k i) = q) (hfit : ∀ i, k i ≤ m i)
        (hb : ∀ i j, (0 < k i ∧ k i < m i) → (0 < k j ∧ k j < m j) → i = j) :
        target ≤ cost k := by
      obtain ⟨p, hp⟩ := pickPivot k hb
      let F := Finset.univ.filter fun i => i ≠ p ∧ 0 < k i
      have hFp : p ∉ F := by simp [F]
      have hpos (i : Fin 4) (hi : i ∈ F) : 0 < m i :=
        lt_of_lt_of_le ((Finset.mem_filter.mp hi).2.2) (hfit i)
      have hk : k = fun i => if i = p then k p else if i ∈ F then m i else 0 := by
        funext i
        by_cases hi : i = p
        · simp [hi]
        · have hb' := hp i hi
          have hfit' := hfit i
          by_cases hn : 0 < k i
          · have he : k i = m i := by omega
            simp [F, hi, he]
          · have hz : k i = 0 := by omega
            simp [F, hi, hz]
      have hs : (∑ i ∈ F, m i) + k p = q := by
        conv_rhs => rw [← hq, hk]
        exact (exactSum F p (k p) hFp).symm
      have hr : q - (∑ i ∈ F, m i) = k p := by omega
      have hbnd := bound F p hFp hpos (by omega) (by rw [hr]; exact hfit p)
      rw [hr] at hbnd
      conv_rhs => rw [hk]
      exact (cancel F p (k p) hFp hpos).mp hbnd
    have trim (a : ℕ) :
        ∀ k : Fin 4 → ℕ, (∑ i, k i) = a → q ≤ a → (∀ i, k i ≤ m i) →
          (∀ i j, (0 < k i ∧ k i < m i) → (0 < k j ∧ k j < m j) → i = j) →
          target ≤ cost k := by
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro k ha hqa hfit hb
        by_cases hEq : a = q
        · exact exactBound k (ha.trans hEq) hfit hb
        have hex : ∃ i, 0 < k i := by
          by_contra h
          have hzero (i : Fin 4) : k i = 0 := by
            have hn : ¬ 0 < k i := fun hi => h ⟨i, hi⟩
            omega
          simp [hzero] at ha
          omega
        obtain ⟨p, hpk, hp⟩ : ∃ p, 0 < k p ∧ ∀ i, i ≠ p → ¬ (0 < k i ∧ k i < m i) := by
          by_cases hpar : ∃ i, 0 < k i ∧ k i < m i
          · obtain ⟨p, hpos, hlt⟩ := hpar
            exact ⟨p, hpos, fun i hi ht => hi (hb i p ht ⟨hpos, hlt⟩)⟩
          · obtain ⟨p, hpos⟩ := hex
            exact ⟨p, hpos, fun i _ ht => hpar ⟨i, ht⟩⟩
        let l (i : Fin 4) := if i = p then k i - 1 else k i
        have hlk (i : Fin 4) : l i ≤ k i := by
          by_cases hi : i = p <;> simp [l, hi]
        have hsum : (∑ i, l i) = a - 1 := by
          have herase : (∑ i ∈ Finset.univ.erase p, l i) =
              ∑ i ∈ Finset.univ.erase p, k i :=
            Finset.sum_congr rfl fun i hi => by simp [l, (Finset.mem_erase.mp hi).1]
          rw [← Finset.sum_erase_add _ l (Finset.mem_univ p), herase]
          rw [← Finset.sum_erase_add _ k (Finset.mem_univ p)] at ha
          simp only [l, if_pos rfl]
          omega
        have hlpartial (i : Fin 4) (hi : 0 < l i ∧ l i < m i) : i = p := by
          by_contra hne
          exact hp i hne (by simpa [l, hne] using hi)
        have hsmall := ih (a - 1) (by omega) l hsum (by omega)
          (fun i => (hlk i).trans (hfit i))
          (fun i j hi hj => (hlpartial i hi).trans (hlpartial j hj).symm)
        apply hsmall.trans
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply Nat.mul_le_mul_left
        apply Finset.prod_le_prod'
        intro t _
        split
        · exact hlk t
        · rfl
    intro k hq hfit hb
    exact trim _ k rfl hq hfit hb
  · intro bound F p hp hpos hs hr
    let r := q - ∑ i ∈ F, m i
    let k (i : Fin 4) := if i = p then r else if i ∈ F then m i else 0
    have hsum : (∑ i, k i) = q := by
      rw [exactSum F p r hp]
      dsimp [r]
      omega
    have hkfit (i : Fin 4) : k i ≤ m i := by
      by_cases hi : i = p
      · subst i
        simpa only [k, if_pos rfl] using hr
      · by_cases hFi : i ∈ F <;> simp [k, hi, hFi]
    have hpivot (i : Fin 4) (hi : 0 < k i ∧ k i < m i) : i = p := by
      by_contra hne
      by_cases hm : i ∈ F <;> simp [k, hne, hm] at hi
    exact (cancel F p r hp hpos).mpr
      (bound k (by omega) hkfit (fun i j hi hj => (hpivot i hi).trans (hpivot j hj).symm))
