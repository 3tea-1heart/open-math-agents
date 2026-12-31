import OMAReductions.R_mo_191526_R3_H1_R1

/-!
The blocks through a point form a cubic graph under singleton intersection
by jangsa's pencil_count. If every edge of a cubic graph lies in a triangle,
the closed neighborhood of each vertex is a four-clique. The two remaining
patterns are the possible neighborhoods of an edge in no triangle.

Source: https://mathoverflow.net/questions/191526
-/

namespace OMA.R_mo_191526_R3_H1_R1_H2_R1

open Finset OMA.S_mo_191526

def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ A ∈ F, ∀ p ∈ A,
      let S := F.filter fun X => p ∈ X ∧ (A ∩ X).card = 1
      ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S,
        (B ∩ C).card = 4 → (B ∩ D).card = 4 → (C ∩ D).card ≠ 4

def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ A ∈ F, ∀ p ∈ A,
      let S := F.filter fun X => p ∈ X ∧ (A ∩ X).card = 1
      ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S,
        (B ∩ C).card = 4 → (B ∩ D).card = 4 → (C ∩ D).card ≠ 1

theorem cover_three {α : Type} [DecidableEq α] {s : Finset α} (size : s.card = 3)
    {x y z : α} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (u : α) (hu : u ∈ s) :
    u = x ∨ u = y ∨ u = z := by
  have sub : ({x, y, z} : Finset α) ⊆ s :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have eq := eq_of_subset_of_card_le sub (by simp [size, xy, xz, yz])
  rw [← eq] at hu
  simpa only [mem_insert, mem_singleton] using hu

theorem cubic {α : Type} [DecidableEq α] (T : Finset α) (S : α → Finset α)
    (sub : ∀ x, S x ⊆ T) (size : ∀ x ∈ T, (S x).card = 3)
    (irr : ∀ x ∈ T, x ∉ S x) (sym : ∀ x ∈ T, ∀ y ∈ S x, x ∈ S y)
    (tri : ∀ x ∈ T, ∀ y ∈ S x, ∃ z ∈ S x, z ∈ S y)
    (x : α) (hx : x ∈ T) (b : α) (hb : b ∈ S x) (c : α) (hc : c ∈ S x)
    (bc : b ≠ c) : c ∈ S b := by
  by_contra miss
  have bt := sub x hb
  have ct := sub x hc
  obtain ⟨d, hd, db⟩ := tri x hx b hb
  have dt := sub x hd
  have bd : b ≠ d := by rintro rfl; exact irr b bt db
  have cd : c ≠ d := by rintro rfl; exact miss db
  have coverX := cover_three (size x hx) hb hc hd bc bd cd
  have dc : d ∈ S c := by
    obtain ⟨e, he, ec⟩ := tri x hx c hc
    rcases coverX e he with rfl | rfl | rfl
    · exact (miss (sym c ct _ ec)).elim
    · exact (irr _ ct ec).elim
    · exact ec
  have xb := sym x hx b hb
  have xd := sym x hx d hd
  have xb' : x ≠ b := by rintro rfl; exact irr x hx hb
  have xc' : x ≠ c := by rintro rfl; exact irr x hx hc
  have xd' : x ≠ d := by rintro rfl; exact irr x hx hd
  have coverD := cover_three (size d dt) xd (sym b bt d db) (sym c ct d dc) xb' xc' bc
  obtain ⟨z, zb, out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x, d} : Finset α).card < (S b).card by simp [size b bt, xd'])
  simp only [mem_insert, mem_singleton, not_or] at out
  have coverB := cover_three (size b bt) xb db zb xd' (Ne.symm out.1) (Ne.symm out.2)
  have zne : z ≠ b := by rintro rfl; exact irr _ bt zb
  have znc : z ≠ c := by rintro rfl; exact miss zb
  obtain ⟨u, ub, uz⟩ := tri b bt z zb
  have zu := sym z (sub b zb) u uz
  rcases coverB u ub with rfl | rfl | rfl
  · exact (coverX z zu).elim zne (fun h => h.elim znc out.2)
  · exact (coverD z zu).elim out.1 (fun h => h.elim zne znc)
  · exact irr _ (sub b zb) uz

theorem main : H1 → H2 → OMA.R_mo_191526_R3_H1_R1.H2 := by
  intro h0 h1 F _ hf hcard reg pairs A ha B hb hAB
  obtain ⟨p, hp⟩ := card_eq_one.mp hAB
  have both : p ∈ A ∧ p ∈ B := mem_inter.mp (hp.symm ▸ mem_singleton_self p)
  let T := F.filter fun X => p ∈ X
  let S := fun X => F.filter fun Y => p ∈ Y ∧ (X ∩ Y).card = 1
  have sub (X) : S X ⊆ T := by
    intro Y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩
  have deg : ∀ X ∈ T, (S X).card = 3 := by
    intro X hx
    exact OMA.R_mo_191526_R3.pencil_count F reg pairs hf.1 hf.2 X
      (mem_filter.mp hx).1 p (mem_filter.mp hx).2
  have irr : ∀ X ∈ T, X ∉ S X := by
    intro X hx h
    have e := (mem_filter.mp h).2.2
    rw [inter_self, hf.1 X (mem_filter.mp hx).1] at e
    contradiction
  have sym : ∀ X ∈ T, ∀ Y ∈ S X, X ∈ S Y := by
    intro X hx Y hy
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2, ?_⟩
    rw [inter_comm]
    exact (mem_filter.mp hy).2.2
  have tri : ∀ X ∈ T, ∀ Y ∈ S X, ∃ Z ∈ S X, Z ∈ S Y := by
    intro X hx Y hy
    by_contra bad
    obtain ⟨C, D, cd, eq⟩ := card_eq_two.mp
      (show ((S X).erase Y).card = 2 by rw [card_erase_of_mem hy, deg X hx])
    have four (Z) (hz : Z ∈ (S X).erase Y) : (Y ∩ Z).card = 4 := by
      obtain ⟨ne, mem⟩ := mem_erase.mp hz
      have zt := mem_filter.mp (sub X mem)
      rcases hf.2 Y (mem_filter.mp hy).1 Z zt.1 ne.symm with one | h
      · exact (bad ⟨Z, mem, mem_filter.mpr ⟨zt.1, zt.2, one⟩⟩).elim
      · exact h
    have ce : C ∈ (S X).erase Y := by rw [eq]; simp
    have de : D ∈ (S X).erase Y := by rw [eq]; simp
    have cm := mem_of_mem_erase ce
    have dm := mem_of_mem_erase de
    obtain ⟨xf, px⟩ := mem_filter.mp hx
    rcases hf.2 C (mem_filter.mp cm).1 D (mem_filter.mp dm).1 cd with one | more
    · exact h1 F hf hcard reg pairs X xf p px Y hy C cm D dm (four C ce) (four D de) one
    · exact h0 F hf hcard reg pairs X xf p px Y hy C cm D dm (four C ce) (four D de) more
  have at' : A ∈ T := mem_filter.mpr ⟨ha, both.1⟩
  refine ⟨insert A (S A), insert_subset ha (fun _ h => (mem_filter.mp h).1), ?_,
    mem_insert_self _ _, mem_insert_of_mem (mem_filter.mpr ⟨hb, both.2, hAB⟩), ?_⟩
  · rw [card_insert_of_notMem (irr A at'), deg A at']
  · intro U hu V hv ne
    rcases mem_insert.mp hu with rfl | hu
    · exact (mem_filter.mp ((mem_insert.mp hv).resolve_left ne.symm)).2.2
    rcases mem_insert.mp hv with rfl | hv
    · rw [inter_comm]
      exact (mem_filter.mp hu).2.2
    exact (mem_filter.mp (cubic T S sub deg irr sym tri A at' U hu V hv ne)).2.2

end OMA.R_mo_191526_R3_H1_R1_H2_R1
