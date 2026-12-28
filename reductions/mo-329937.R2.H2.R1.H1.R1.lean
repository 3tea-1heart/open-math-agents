import OMAReductions.R_mo_329937_R2_H2_R1
import Mathlib

namespace OMA.R_mo_329937_R2_H2_R1_H1_R1
open OMA.S_mo_329937

/- Recolor an entire color class among the neighbors of L simultaneously.
   Its members are mutually disjoint. Only the original lines remain. -/
private theorem locked {n : ℕ} {T : Finset (Finset (Fin n))}
    {L : Finset (Fin n)} (bad : ¬ IsColorable T (n - 1))
    (c : Finset (Fin n) → Fin (n - 1))
    (proper : ∀ A ∈ T.erase L, ∀ B ∈ T.erase L, A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) (i : Fin (n - 1)) :
    ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i ∧
      ∀ j : Fin (n - 1), j ≠ i → ∃ C ∈ T.erase L, (B ∩ C).Nonempty ∧ c C = j := by
  classical
  by_contra h
  let move := fun B => B ∈ T.erase L ∧ (L ∩ B).Nonempty ∧ c B = i
  have spare (B : Finset (Fin n)) : ∃ j : Fin (n - 1), move B →
      j ≠ i ∧ ∀ C ∈ T.erase L, (B ∩ C).Nonempty → c C ≠ j := by
    by_cases m : move B
    · by_contra e
      apply h
      refine ⟨B, m.1, m.2.1, m.2.2, ?_⟩
      intro j hj
      by_contra no
      exact e ⟨j, fun _ => ⟨hj, fun C hc hit eq => no ⟨C, hc, hit, eq⟩⟩⟩
    · exact ⟨i, fun hm => (m hm).elim⟩
  choose f hf using spare
  let d := fun B => if move B then f B else c B
  have safe (B) (hb : B ∈ T.erase L) (hit : (L ∩ B).Nonempty) : d B ≠ i := by
    by_cases m : move B
    · simpa only [d, if_pos m] using (hf B m).1
    · simp only [d, if_neg m]
      exact fun eq => m ⟨hb, hit, eq⟩
  have sep (A) (ha : A ∈ T.erase L) (B) (hb : B ∈ T.erase L)
      (ne : A ≠ B) (hit : (A ∩ B).Nonempty) : d A ≠ d B := by
    have old := proper A ha B hb ne hit
    by_cases ma : move A
    · have mb : ¬ move B := fun m => old (ma.2.2.trans m.2.2.symm)
      simpa only [d, if_pos ma, if_neg mb] using Ne.symm ((hf A ma).2 B hb hit)
    · by_cases mb : move B
      · rw [Finset.inter_comm] at hit
        simpa only [d, if_neg ma, if_pos mb] using (hf B mb).2 A ha hit
      · simpa only [d, if_neg ma, if_neg mb] using old
  apply bad
  refine ⟨fun A => if A = L then i else d A, ?_⟩
  intro A ha B hb ne hit
  by_cases ea : A = L
  · subst A
    have eb := Ne.symm ne
    simpa only [if_pos rfl, if_neg eb] using Ne.symm (safe B (Finset.mem_erase.mpr ⟨eb, hb⟩) hit)
  by_cases eb : B = L
  · subst B
    rw [Finset.inter_comm] at hit
    simpa only [if_neg ea, if_pos rfl] using safe A (Finset.mem_erase.mpr ⟨ea, ha⟩) hit
  simpa only [if_neg ea, if_neg eb] using
    sep A (Finset.mem_erase.mpr ⟨ea, ha⟩) B (Finset.mem_erase.mpr ⟨eb, hb⟩) ne hit

/-- Every color has a locked long representative. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, 3 < B.card ∧ (L ∩ B).Nonempty ∧ c B = i ∧
        ∀ j : Fin (n - 1), j ≠ i → ∃ C ∈ T.erase L, (B ∩ C).Nonempty ∧ c C = j) →
    IsColorable T (n - 1)

/-- A triple meeting a deleted long line has at least n-2 other neighbors. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ∀ T : Finset (Finset (Fin n)),
    IsLinear T → (∀ L ∈ T, 2 < L.card) →
    (∃ A ∈ T, ∃ B ∈ T, A.card ≠ B.card) →
    (∀ W : Finset (Fin n), W.card = 3 → ∃ A ∈ T, 2 ≤ (W ∩ A).card) →
    2 ≤ (T.filter (fun L => 3 < L.card)).card →
    (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i ∧
        ∀ j : Fin (n - 1), j ≠ i → ∃ C ∈ T.erase L, (B ∩ C).Nonempty ∧ c C = j) →
    (∃ L ∈ T, 3 < L.card ∧ ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ B.card = 3 ∧
      n - 2 ≤ ((T.erase L).filter (fun C => C ≠ B ∧ (B ∩ C).Nonempty)).card) →
    IsColorable T (n - 1)

theorem main : H1 → H2 → OMA.R_mo_329937_R2_H2_R1.H1 := by
  classical
  intro longs triples n lo hi T lin sizes mix cover two replaceAll
  by_contra bad
  have forced : (∀ L ∈ T, 3 < L.card → ∀ P : Finset (Finset (Fin n)),
      P.Nonempty → (∀ A ∈ P, A.card = 3) →
      IsLinear (T.erase L ∪ P) →
      ∃ c : Finset (Fin n) → Fin (n - 1),
      (∀ A ∈ (T.erase L ∪ P), ∀ B ∈ (T.erase L ∪ P), A ≠ B →
        (A ∩ B).Nonempty → c A ≠ c B) ∧
      ∀ i : Fin (n - 1), ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ c B = i ∧
        ∀ j : Fin (n - 1), j ≠ i → ∃ C ∈ T.erase L, (B ∩ C).Nonempty ∧ c C = j) := by
    intro L hL big P hp hs hl
    obtain ⟨c, proper, _⟩ := replaceAll L hL big P hp hs hl
    refine ⟨c, proper, locked (L := L) bad c ?_⟩
    intro A ha B hb
    exact proper A (Finset.mem_union_left _ ha) B (Finset.mem_union_left _ hb)
  by_cases ht : ∃ L ∈ T, 3 < L.card ∧ ∃ B ∈ T.erase L, (L ∩ B).Nonempty ∧ B.card = 3 ∧
      n - 2 ≤ ((T.erase L).filter (fun C => C ≠ B ∧ (B ∩ C).Nonempty)).card
  · exact bad (triples n lo hi T lin sizes mix cover two forced ht)
  apply bad
  apply longs n lo hi T lin sizes mix cover two
  intro L hL big P hp hs hl
  obtain ⟨c, proper, tight⟩ := forced L hL big P hp hs hl
  refine ⟨c, proper, ?_⟩
  intro i
  obtain ⟨B, hb, touch, col, full⟩ := tight i
  refine ⟨B, hb, ?_, touch, col, full⟩
  by_contra small
  have sz := sizes B (Finset.mem_of_mem_erase hb)
  apply ht
  refine ⟨L, hL, big, B, hb, touch, by omega, ?_⟩
  let N := (T.erase L).filter (fun C => C ≠ B ∧ (B ∩ C).Nonempty)
  have sub : (Finset.univ.erase i) ⊆ N.image c := by
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    obtain ⟨C, hc, hit, eq⟩ := full j ne
    have diff : C ≠ B := fun e => ne (eq.symm.trans ((congrArg c e).trans col))
    exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hc, diff, hit⟩, eq⟩
  have le : (Finset.univ.erase i).card ≤ N.card :=
    (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at le
  change n - 2 ≤ N.card
  omega

end OMA.R_mo_329937_R2_H2_R1_H1_R1
