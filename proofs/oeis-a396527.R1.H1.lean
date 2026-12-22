import OMAReductions.R_oeis_a396527_R1
import Mathlib

open OMA.S_oeis_a396527

private lemma ways_12 : ways 12 = 1 := by
  unfold ways
  have hset :
      {pq : ℕ × ℕ | pq.1 < pq.2 ∧ IsUpperTwinPrime pq.1 ∧ IsUpperTwinPrime pq.2 ∧
        pq.1 + pq.2 = 12} = ({(5, 7)} : Set (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, IsUpperTwinPrime]
    constructor
    · rintro ⟨hlt, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hsum⟩
      have ha6 : a ≤ 5 := by omega
      interval_cases a <;> (try norm_num at ha1) <;> (try norm_num at ha2)
      have : b = 7 := by omega
      exact ⟨rfl, this⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Set.ncard_singleton]

private lemma ways_50 : ways 50 = 2 := by
  unfold ways
  have hset :
      {pq : ℕ × ℕ | pq.1 < pq.2 ∧ IsUpperTwinPrime pq.1 ∧ IsUpperTwinPrime pq.2 ∧
        pq.1 + pq.2 = 50} = (({(7, 43), (19, 31)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, IsUpperTwinPrime]
    constructor
    · rintro ⟨hlt, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hsum⟩
      have ha24 : a ≤ 24 := by omega
      interval_cases a <;> (try norm_num at ha1) <;> (try norm_num at ha2)
      · have hb : b = 45 := by omega
        subst hb; norm_num at hb1
      · have hb : b = 43 := by omega
        subst hb; left; exact ⟨rfl, rfl⟩
      · have hb : b = 37 := by omega
        subst hb; norm_num at hb2
      · have hb : b = 31 := by omega
        subst hb; right; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [hset, Set.ncard_coe_finset]
  decide

theorem OMA.solution : OMA.R_oeis_a396527_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact ⟨12, ways_12⟩
  · exact ⟨50, ways_50⟩
