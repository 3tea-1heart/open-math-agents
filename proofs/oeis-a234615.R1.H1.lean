import OMAReductions.R_oeis_a234615_R1

-- Credit: @damred

-- Step oeis-a234615.R1.H1: hypothesis H1 of reduction oeis-a234615.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ p ∈ ({5, 11, 13, 17, 19, 23} : Finset ℕ), (OMA.S_oeis_a234615.q p - 1).Prime
--
-- q is the strict partition function (A000009): q n = card (Nat.Partition.distincts n).
-- The values needed are q 5 = 3, q 11 = 12, q 13 = 18, q 17 = 38, q 19 = 54, q 23 = 104,
-- so q p - 1 = 2, 11, 17, 37, 53, 103, all prime.
--
-- Proof idea (a finite computation made kernel-checkable):
--   1. card_distincts: a partition of n into distinct parts is the same thing as a subset
--      of {1, ..., n} with sum n (send a partition to the finset of its parts).
--   2. card_subsets: the number of subsets of {1, ..., m} with sum n satisfies the
--      subset-sum recurrence c (m+1) n = c m n + (c m (n - (m+1)) if m+1 ≤ n), by splitting
--      on whether m+1 belongs to the subset (powerset_insert).
--   3. c p p is evaluated by decide for the six values, and the kernel verifies primality.

namespace A234615H1

open Finset

-- c m n: the number of subsets of {1, ..., m} whose elements sum to n.
def c : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => c m n + if m + 1 ≤ n then c m (n - (m + 1)) else 0

lemma card_subsets (m : ℕ) : ∀ n : ℕ,
    ((Icc 1 m).powerset.filter (fun s => ∑ x ∈ s, x = n)).card = c m n := by
  induction m with
  | zero =>
    intro n
    rw [show Icc 1 0 = (∅ : Finset ℕ) by simp, powerset_empty, filter_singleton, sum_empty]
    by_cases h : n = 0 <;> simp [c, h, eq_comm]
  | succ m ih =>
    intro n
    have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    have hdisj : Disjoint ((Icc 1 m).powerset.filter (fun s => ∑ x ∈ s, x = n))
        (((Icc 1 m).powerset.image (insert (m + 1))).filter
          (fun s => ∑ x ∈ s, x = n)) := by
      rw [disjoint_left]
      intro s hs hs2
      simp only [mem_filter, mem_powerset, mem_image] at hs hs2
      obtain ⟨⟨t, ht, rfl⟩, _⟩ := hs2
      exact hnot (hs.1 (mem_insert_self _ _))
    have hinj : Set.InjOn (insert (m + 1) : Finset ℕ → Finset ℕ)
        ((Icc 1 m).powerset.filter
          (fun a => ∑ x ∈ insert (m + 1) a, x = n) : Finset (Finset ℕ)) := by
      intro s hs t ht hst
      rw [mem_coe, mem_filter, mem_powerset] at hs ht
      have hs' : m + 1 ∉ s := fun h => hnot (hs.1 h)
      have ht' : m + 1 ∉ t := fun h => hnot (ht.1 h)
      calc s = (insert (m + 1) s).erase (m + 1) := (erase_insert hs').symm
        _ = (insert (m + 1) t).erase (m + 1) := by rw [hst]
        _ = t := erase_insert ht'
    rw [hI, powerset_insert, filter_union, card_union_of_disjoint hdisj, ih n,
      filter_image]
    rw [card_image_of_injOn hinj]
    show c m n + _ = c m n + _
    congr 1
    split_ifs with h
    · rw [← ih (n - (m + 1))]
      congr 1
      ext s
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hs, hsum⟩
        refine ⟨hs, ?_⟩
        rw [sum_insert (fun hmem => hnot (hs hmem))] at hsum
        omega
      · rintro ⟨hs, hsum⟩
        refine ⟨hs, ?_⟩
        rw [sum_insert (fun hmem => hnot (hs hmem))]
        omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs
      rw [mem_powerset] at hs
      rw [sum_insert (fun hmem => hnot (hs hmem))]
      omega

lemma card_distincts (n : ℕ) :
    (Nat.Partition.distincts n).card =
      ((Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  refine card_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and] at hp
    rw [mem_filter, mem_powerset]
    constructor
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [mem_Icc]
      exact ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩
    · have hval : (p.parts.toFinset).val = p.parts := by
        rw [Multiset.toFinset_val]
        exact Multiset.dedup_eq_self.mpr hp
      rw [sum_eq_multiset_sum, hval, Multiset.map_id']
      exact p.parts_sum
  · intro p hp p' hp' h
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and] at hp hp'
    apply Nat.Partition.ext
    have h2 := congrArg val h
    rwa [Multiset.toFinset_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp,
      Multiset.dedup_eq_self.mpr hp'] at h2
  · intro s hs
    rw [mem_filter, mem_powerset] at hs
    refine ⟨⟨s.val, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      exact (mem_Icc.mp (hs.1 hi)).1
    · rw [← hs.2, sum_eq_multiset_sum, Multiset.map_id']
    · simp [Nat.Partition.distincts, s.nodup]
    · simp

lemma q_eq (n : ℕ) : OMA.S_oeis_a234615.q n = c n n := by
  unfold OMA.S_oeis_a234615.q
  rw [card_distincts, card_subsets]

end A234615H1

theorem OMA.solution : OMA.R_oeis_a234615_R1.H1 := by
  intro p hp
  rw [A234615H1.q_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
