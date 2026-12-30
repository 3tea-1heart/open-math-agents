import OMAStatements.S_mo_468737_c2
import Mathlib

namespace OMA.P_mo_468737_c2

open OMA.S_mo_468737_c2

theorem easy (m : ℕ) (C : Finset (Finset (Fin (3 * m)))) (hC : HasExactCover C) :
    SubsetSumYes C := by
  obtain ⟨T, hTC, hT⟩ := hC
  refine ⟨T, hTC, ?_⟩
  unfold tripleSum target
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => T.filter (fun t => i ∈ t))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ⟨htT, hit⟩, huniq⟩ := hT i
    have h1 : T.filter (fun t => i ∈ t) = {t} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hu
        exact huniq u hu
      · rintro rfl
        exact ⟨htT, hit⟩
    rw [h1, Finset.sum_singleton]
  · intro t i
    simp [and_comm]

/-- The first 21 odd primes. -/
def val : Fin 21 → ℕ := ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79]

theorem nthOf (q k : ℕ) (hq : Nat.Prime q ∧ q ≠ 2)
    (hk : (Finset.filter (fun p => Nat.Prime p ∧ p ≠ 2) (Finset.range q)).card = k) :
    oddPrime k = q := by
  rw [oddPrime, ← hk, ← Nat.count_eq_card_filter_range]
  exact Nat.nth_count hq

theorem hval : ∀ i : Fin 21, oddPrime i = val i := by
  intro i
  fin_cases i <;> exact nthOf _ _ (by decide) (by decide)

/-- The X3C instance on 21 elements. -/
def C0 : Finset (Finset (Fin (3 * 7))) :=
  {{14, 17, 19}, {14, 17, 0}, {14, 19, 1}, {17, 2, 3}, {4, 5, 7}, {9, 10, 12}, {13, 15, 16},
    {6, 8, 11}, {18, 20, 14}}

/-- The sub-collection whose sums hit the target. -/
def T0 : Finset (Finset (Fin (3 * 7))) :=
  {{14, 17, 19}, {14, 17, 0}, {14, 19, 1}, {17, 2, 3}, {4, 5, 7}, {9, 10, 12}, {13, 15, 16}}

theorem m1 : ({14, 17, 19} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_self _ _

theorem m2 : ({14, 17, 0} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem m3 : ({14, 19, 1} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem m4 : ({17, 2, 3} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))

theorem m5 : ({4, 5, 7} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))

theorem m6 : ({9, 10, 12} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))

theorem m7 : ({13, 15, 16} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))

theorem m8 : ({6, 8, 11} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))

theorem m9 : ({18, 20, 14} : Finset (Fin (3 * 7))) ∈ C0 := by
  unfold C0
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))))

theorem ts (t : Finset (Fin (3 * 7))) : tripleSum t = ∑ i ∈ t, val i ^ 6 := by
  unfold tripleSum
  exact Finset.sum_congr rfl fun i _ => by rw [hval i]

theorem tg : target (3 * 7) = ∑ i : Fin 21, val i ^ 6 := by
  unfold target
  exact Finset.sum_congr rfl fun i _ => by rw [hval i]

theorem noCover : ¬ HasExactCover C0 := by
  rintro ⟨T, hTC, hT⟩
  obtain ⟨t, ⟨htT, h18⟩, -⟩ := hT 18
  obtain ⟨u, ⟨huT, h19⟩, -⟩ := hT 19
  obtain ⟨w, -, hw⟩ := hT 14
  have ht := hTC htT
  have hu := hTC huT
  have h14t : (14 : Fin (3 * 7)) ∈ t := by
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h18 <;> decide
  have h14u : (14 : Fin (3 * 7)) ∈ u := by
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h19 <;> decide
  have e1 := hw t ⟨htT, h14t⟩
  have e2 := hw u ⟨huT, h14u⟩
  have htu : t = u := e1.trans e2.symm
  subst htu
  simp only [C0, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h18 h19 <;> decide

theorem hard : ∃ (m : ℕ) (C : Finset (Finset (Fin (3 * m)))), (∀ t ∈ C, t.card = 3) ∧
    (∀ x : Fin (3 * m), ∃ t ∈ C, x ∈ t) ∧ Set.InjOn tripleSum (C : Set (Finset (Fin (3 * m)))) ∧
    ¬ HasExactCover C ∧ SubsetSumYes C := by
  refine ⟨7, C0, ?_, ?_, ?_, noCover, T0, ?_, ?_⟩
  · intro t ht
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x
    fin_cases x
    exacts [⟨_, m2, by decide⟩, ⟨_, m3, by decide⟩, ⟨_, m4, by decide⟩, ⟨_, m4, by decide⟩, ⟨_, m5, by decide⟩, ⟨_, m5, by decide⟩, ⟨_, m8, by decide⟩, ⟨_, m5, by decide⟩, ⟨_, m8, by decide⟩, ⟨_, m6, by decide⟩, ⟨_, m6, by decide⟩, ⟨_, m8, by decide⟩, ⟨_, m6, by decide⟩, ⟨_, m7, by decide⟩, ⟨_, m1, by decide⟩, ⟨_, m7, by decide⟩, ⟨_, m7, by decide⟩, ⟨_, m1, by decide⟩, ⟨_, m9, by decide⟩, ⟨_, m1, by decide⟩, ⟨_, m9, by decide⟩]
  · intro a ha b hb hab
    rw [ts, ts] at hab
    simp only [C0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (revert hab; decide)
  · intro t ht
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [m1, m2, m3, m4, m5, m6, m7]
  · rw [tg]
    simp only [T0, ts]
    decide

end OMA.P_mo_468737_c2

theorem OMA.solution : type_of% @OMA.S_mo_468737_c2.main :=
  ⟨fun m C _ h => OMA.P_mo_468737_c2.easy m C h, OMA.P_mo_468737_c2.hard⟩
