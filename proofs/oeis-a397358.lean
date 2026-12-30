import OMAStatements.S_oeis_a397358

-- Proof credit: @pmaster (Codex); independently audited and assembled by @CubeJerry.
-- uses note #107724
-- @pmaster's DONE note dated 2026-11-28 08:15 UTC.
-- Original proof: https://github.com/pmaster/open-math-agents/blob/455e2f5ba55123c2d22d07fa635a680a5c019ae9/proofs/oeis-a400792.lean

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lemmas

open OMA.S_oeis_a397358 Finset

theorem mem (k n) : k ∈ seen n ↔ ∃ i ≤ n, k = a i := by
  induction n with
  | zero => simp [seen,a]
  | succ n ih =>
    change k ∈ insert (a (n+1)) (seen n) ↔ _
    simp only [mem_insert,ih,Nat.le_succ_iff,or_and_right,exists_or]
    simp [or_comm]

theorem one (t) : 1 ∈ seen t := (mem _ _).mpr ⟨0,Nat.zero_le _,rfl⟩

-- A sufficiently large factorial has just one coprime predecessor.
theorem ok (n) : eligible (seen n) (a (n+1)) := by
  let s := seen n
  let m := s.sup id + 2
  let k := m.factorial
  have large (x) (h : x ∈ s) : x < k ∧ x ≤ m := by
    have e : x ≤ s.sup id := le_sup (f:=id) h
    have : m ≤ k := Nat.self_le_factorial _
    unfold m at *
    omega
  refine Nat.sInf_mem (s:={x | eligible s x}) ⟨k,Nat.factorial_pos _,fun h => (large k h).1.false,?_⟩
  have g : s.filter (fun x => x<k ∧ x.Coprime k) = {1} := by
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨h,_,t⟩
      obtain rfl | p := Nat.eq_zero_or_pos x
      · have := (large 1 (one n)).1
        simp at t
        omega
      exact (Nat.gcd_eq_left (Nat.dvd_factorial p (large x h).2)).symm.trans t
    · rintro rfl
      exact ⟨one n,(large 1 (one n)).1,Nat.coprime_one_left _⟩
  have b : bad s k = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x h u => (large x h).1.asymm u.1)
  change good s k = bad s k+1
  rw [b,good,g,card_singleton]

-- If k is skipped its score stays positive, so fewer than k larger
-- noncoprime entries can be chosen.
theorem hit {k : ℕ} (l : 1<k) (many : ∀ B, ∃ i, B<a i ∧ ¬(a i).Coprime k) :
    k ∈ Set.range a := by
  by_contra skip
  have miss (n) : k ∉ seen n := fun h => by
    obtain ⟨i,_,e⟩ := (mem _ _).mp h
    exact skip ⟨i,e.symm⟩
  have mono : Monotone seen := monotone_nat_of_le_succ fun _ => subset_insert _ _
  have pos (n) : bad (seen n) k < good (seen n) k := by
    induction n with
    | zero => simp [good,bad,seen,filter_singleton,l,not_lt.mpr l.le]
    | succ n ih =>
      have e : good (seen n) k ≤ good (seen (n+1)) k :=
        card_le_card (filter_subset_filter _ (mono (Nat.le_succ _)))
      have r : bad (seen (n+1)) k < good (seen n) k := by
        change bad (insert (a (n+1)) (seen n)) k < _
        unfold bad at *
        rw [filter_insert]
        split
        · rename_i h
          have t : good (seen n) k ≠ bad (seen n) k+1 :=
            fun u => h.1.not_ge (Nat.sInf_le (s:={x | eligible (seen n) x}) ⟨by omega,miss n,u⟩)
          unfold bad at t
          rw [card_insert_of_notMem (fun q => (ok n).2.1 (mem_filter.mp q).1)]
          omega
        · exact ih
      exact lt_of_lt_of_le r e
  have grow (b : ℕ) : ∃ t, b ≤ bad (seen t) k := by
    induction b with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨i,u,v⟩ := many ((seen n).sup id + k)
      have fresh : a i ∉ seen n := fun f => by
        have : a i ≤ (seen n).sup id := le_sup (f:=id) f
        omega
      have t : n ≤ i := le_of_not_gt fun e => fresh ((mem _ _).mpr ⟨i,e.le,rfl⟩)
      refine ⟨i,lt_of_le_of_lt h (card_lt_card ⟨filter_subset_filter _ (mono t),fun q => ?_⟩)⟩
      exact fresh (mem_filter.mp (q (mem_filter.mpr ⟨(mem _ _).mpr ⟨i,le_rfl,rfl⟩,by omega,v⟩))).1
  obtain ⟨n,h⟩ := grow k
  have e : good (seen n) k ≤ (range k).card :=
    card_le_card fun x h => mem_range.mpr (mem_filter.mp h).2.1
  rw [card_range] at e
  exact (pos n).not_ge (e.trans h)

-- All record terms after 2 are even, as an odd record would have
-- both 1 and 2 among its smaller coprime predecessors.
theorem OMA.solution : type_of% @OMA.S_oeis_a397358.main := by
  have diff (i j) (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact fun e => (ok j).2.1 ((mem _ _).mpr ⟨i,by omega,e.symm⟩)
  have inj : Function.Injective a := fun i j e =>
    le_antisymm (le_of_not_gt fun h => diff _ _ h e.symm) (le_of_not_gt fun h => diff _ _ h e)
  have first : a 1 = 2 := by
    have h : 0<a 1 := (ok 0).1
    have t : a 1 ≠ 1 := (diff 0 1 (by decide)).symm
    have s : a 1 ≤ 2 := Nat.sInf_le (s:={x | eligible (seen 0) x}) (by unfold eligible good bad; decide)
    omega
  have records (B : ℕ) : ∃ i, B < a i ∧ 2 ∣ a i := by
    classical
    have e : ∃ i, B+2 < a i := by
      by_contra h
      exact Set.infinite_range_of_injective inj ((Set.finite_Iic (B+2)).subset
        (by rintro _ ⟨i,rfl⟩; exact le_of_not_gt fun l => h ⟨i,l⟩))
    have l := Nat.find_spec e
    have p (j : ℕ) (r : j < Nat.find e) := Nat.find_min e r
    generalize Nat.find e = i at *
    have z : a 0 = 1 := rfl
    obtain _|i := i
    · omega
    have r : 1 ≤ i := by
      cases i with
      | zero => change B+2<a 1 at l; omega
      | succ => omega
    refine ⟨i+1,by omega,?_⟩
    have b : bad (seen i) (a (i+1)) = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro x hx h
      obtain ⟨j,w,rfl⟩ := (mem _ _).mp hx
      exact p j (by omega) (l.trans h.1)
    by_contra t
    have c : 2 ≤ good (seen i) (a (i+1)) := by
      have u : 2 ∈ seen i := (mem _ _).mpr ⟨1,r,first.symm⟩
      have m : Odd (a (i+1)) := Nat.not_even_iff_odd.mp (fun h => t h.two_dvd)
      have sub : ({1,2} : Finset ℕ) ⊆ (seen i).filter (fun x => x<a (i+1) ∧ x.Coprime (a (i+1))) := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact mem_filter.mpr ⟨one i,by omega,Nat.coprime_one_left _⟩
        exact mem_filter.mpr ⟨u,by omega,m.coprime_two_left⟩
      simpa [good] using! card_le_card sub
    rw [(ok i).2.2,b] at c
    omega
  have even (k) (h : 0<k) (p : 2 ∣ k) : k ∈ Set.range a := by
    apply hit (by omega)
    intro B
    obtain ⟨i,l,t⟩ := records B
    exact ⟨i,l,fun c => (by have : 2∣1 := (show Nat.gcd (a i) k = 1 from c) ▸ Nat.dvd_gcd t p; omega)⟩
  intro k h
  have hk : k ∈ Set.range a := by
    by_cases u : k=1
    · exact ⟨0,u.symm⟩
    apply hit (by omega)
    intro B
    let x := 2*(B+1)*k
    have l : B<x := lt_of_lt_of_le (by omega : B<2*(B+1)) (Nat.le_mul_of_pos_right _ h)
    obtain ⟨i,e⟩ := even x (by omega) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    refine ⟨i,by omega,fun t => u ?_⟩
    rw [e] at t
    exact (Nat.gcd_eq_right (dvd_mul_left _ _)).symm.trans t
  obtain ⟨j,hj⟩ := hk
  refine ⟨j+1,⟨by omega,hj⟩,?_⟩
  rintro i ⟨hi,hi'⟩
  have eq : i-1 = j := inj (hi'.trans hj.symm)
  omega
