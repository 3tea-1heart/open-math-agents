import OMAReductions.R_arxiv_1809_08324_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Count arcs within an out-neighbourhood. In the absence of a directed
triangle, the out-neighbours of any of its vertices avoid the original
vertex and all its in-neighbours. At a vertex of large indegree this
forces equality in the count. The resulting intersections cannot fit
in the five remaining vertices.
-/

open Finset

theorem OMA.solution : OMA.R_arxiv_1809_08324_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ R _ hn hasym hdeg
  classical
  by_contra h
  let O (v : V) := univ.filter (R v)
  let I (v : V) := univ.filter (fun w => R w v)
  have out (v w : V) : w ∈ O v ↔ R v w := by simp [O]
  have inc (v w : V) : w ∈ I v ↔ R w v := by simp [I]
  have hpos := Fintype.card_pos (α := V)
  have deg (v : V) : Fintype.card V ≤ 3 * (O v).card := by
    have hd : (Fintype.card V : ℝ) ≤ 3 * ((O v).card : ℝ) := by
      dsimp [O]
      linarith [hdeg v]
    exact_mod_cast hd
  have balance (S : Finset V) :
      ∑ x ∈ S, (S ∩ I x).card = ∑ x ∈ S, (S ∩ O x).card := by
    have hi (x : V) : S ∩ I x = S.filter (fun y => R y x) := by
      ext y
      simp [inc]
    have ho (x : V) : S ∩ O x = S.filter (R x) := by
      ext y
      simp [out]
    simp_rw [hi, ho, card_filter]
    rw [sum_comm]
  have count (S : Finset V) :
      2 * (∑ x ∈ S, (S ∩ O x).card) + S.card ≤ S.card * S.card := by
    have hl (x : V) (hx : x ∈ S) :
        (S ∩ I x).card + (S ∩ O x).card + 1 ≤ S.card := by
      have dis : Disjoint (S ∩ I x) (S ∩ O x) := by
        apply disjoint_left.mpr
        intro y hy hz
        exact hasym x y ((out x y).mp (mem_inter.mp hz).2) ((inc x y).mp (mem_inter.mp hy).2)
      have sub : (S ∩ I x) ∪ (S ∩ O x) ⊆ S.erase x := by
        intro y hy
        rcases mem_union.mp hy with hi | ho
        · obtain ⟨hs, hr⟩ := mem_inter.mp hi
          exact mem_erase.mpr ⟨by rintro rfl; exact hasym _ _ ((inc _ _).mp hr) ((inc _ _).mp hr), hs⟩
        · obtain ⟨hs, hr⟩ := mem_inter.mp ho
          exact mem_erase.mpr ⟨by rintro rfl; exact hasym _ _ ((out _ _).mp hr) ((out _ _).mp hr), hs⟩
      have hc := card_le_card sub
      rw [card_union_of_disjoint dis, card_erase_of_mem hx] at hc
      have := card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
      omega
    have ht := sum_le_sum hl
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, balance] at ht
    rwa [two_mul]
  let D (v : V) := insert v (I v)
  have dcard (v : V) : (D v).card = (I v).card + 1 := by
    exact card_insert_of_notMem fun hv => hasym v v ((inc v v).mp hv) ((inc v v).mp hv)
  have avoid (v a : V) (ha : a ∈ O v) : O a ⊆ (D v)ᶜ := by
    intro w hw
    apply mem_compl.mpr
    have hva := (out v a).mp ha
    intro hw'
    rcases mem_insert.mp hw' with rfl | hi
    · exact hasym _ _ hva ((out _ _).mp hw)
    · exact h ⟨v, a, w, hva, (out _ _).mp hw, (inc _ _).mp hi⟩
  have self (v : V) : O v ⊆ (D v)ᶜ := by
    intro a ha
    apply mem_compl.mpr
    intro hi
    have hr := (out _ _).mp ha
    rcases mem_insert.mp hi with rfl | hi
    · exact hasym _ _ hr hr
    · exact hasym _ _ hr ((inc _ _).mp hi)
  have fit (v a : V) (ha : a ∈ O v) :
      (O v).card + (O a).card + (I v).card + 1 ≤
        Fintype.card V + (O v ∩ O a).card := by
    have hu := card_le_card (union_subset (self v) (avoid v a ha))
    rw [card_compl, dcard] at hu
    have hd := card_le_univ (D v)
    rw [dcard] at hd
    have he := card_union_add_card_inter (O v) (O a)
    omega
  have large (v : V) (hv : Fintype.card V ≤ 3 * (I v).card) :
      Fintype.card V = 9 ∧ (O v).card = 3 ∧ (I v).card = 3 := by
    have ho := deg v
    have hc := count (O v)
    obtain ⟨a, ha, hlt⟩ : ∃ a ∈ O v, 2 * (O v ∩ O a).card < (O v).card := by
      apply exists_lt_of_sum_lt
      rw [← mul_sum, sum_const, smul_eq_mul]
      omega
    have hf := fit v a ha
    have hd := deg a
    omega
  have hle (v : V) (_ : v ∈ univ) : (I v).card ≤ (O v).card := by
    by_contra! hv
    have t := deg v
    have := large v (by omega)
    omega
  have hbal := balance univ
  simp only [univ_inter] at hbal
  have allv (v : V) := large v (by rw [(sum_eq_sum_iff_of_le hle).mp hbal v (mem_univ _)]; exact deg v)
  have common (v a : V) (ha : a ∈ O v) : (O v ∩ O a).card = 1 := by
    have hlow (b : V) (hb : b ∈ O v) : 1 ≤ (O v ∩ O b).card := by
      have := fit v b hb
      have hv := allv v
      have he := allv b
      omega
    have hc := count (O v)
    have he := allv v
    rw [he.2.1] at hc
    have hs := sum_le_sum hlow
    rw [sum_const, smul_eq_mul, mul_one] at hs
    apply Eq.symm
    apply (sum_eq_sum_iff_of_le hlow).mp _ a ha
    rw [sum_const, smul_eq_mul, mul_one]
    omega
  let v : V := Classical.arbitrary _
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (O v).card by rw [(allv v).2.1]; decide)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (O v ∩ O a).card by rw [common v a ha]; decide)
  obtain ⟨hbv, hba⟩ := mem_inter.mp hb
  have hu := card_le_card (union_subset (union_subset (self v) (avoid v a ha)) (avoid v b hbv))
  rw [card_compl, dcard] at hu
  have h1 := card_union_add_card_inter (O v) (O a)
  have h2 := card_union_add_card_inter (O v ∪ O a) (O b)
  rw [union_inter_distrib_right] at h2
  have h3 := card_union_le (O v ∩ O b) (O a ∩ O b)
  have hv := allv v
  have h4 := allv a
  have h5 := allv b
  have h6 := common v a ha
  have h7 := common v b hbv
  have h8 := common a b hba
  omega
