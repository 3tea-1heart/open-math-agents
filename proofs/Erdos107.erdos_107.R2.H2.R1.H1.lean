import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1

namespace OMA.P_Erdos107_R2_H2_R1_H1

open Finset

def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

lemma turn_trans {a b c d : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h : 0 < turn a b c) (h' : 0 < turn b c d) : 0 < turn a b d ∧ 0 < turn a c d := by
  unfold turn at *
  constructor <;> nlinarith [mul_pos (sub_pos.2 (hbc.trans hcd)) h, mul_pos (sub_pos.2 hab) h',
    mul_pos (sub_pos.2 hcd) h, mul_pos (sub_pos.2 (hab.trans hbc)) h']

section
variable {ι : Type*} [LinearOrder ι] {P : ι → ℝ × ℝ}

def IsCup (P : ι → ℝ × ℝ) (C : Finset ι) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < turn (P i) (P j) (P k)

lemma insert_max (hmono : StrictMono fun i => (P i).1) {C : Finset ι} (hC : IsCup P C)
    {u x y : ι} (hu : u ∈ C) (hx : x ∈ C) (hux : u < x) (hxy : x < y) (hmax : ∀ z ∈ C, z ≤ x)
    (hpre : ∀ z ∈ C, z < x → z ≤ u) (ht : 0 < turn (P u) (P x) (P y)) : IsCup P (insert y C) := by
  intro i hi j hj k hk hij hjk
  have hky : k ≤ y := (mem_insert.1 hk).elim le_of_eq fun h => (hmax k h).trans hxy.le
  have hi' := mem_of_mem_insert_of_ne hi (hij.trans (hjk.trans_le hky)).ne
  have hj' := mem_of_mem_insert_of_ne hj (hjk.trans_le hky).ne
  by_cases hkC : k ∈ C
  · exact hC i hi' j hj' k hkC hij hjk
  rw [(mem_insert.1 hk).resolve_right hkC]
  have key : ∀ z ∈ C, z < x → 0 < turn (P z) (P x) (P y) := fun z hz h => by
    obtain h' | rfl := (hpre z hz h).lt_or_eq
    · exact (turn_trans (hmono h') (hmono hux) (hmono hxy) (hC z hz u hu x hx h' hux) ht).2
    · exact ht
  obtain h | rfl := (hmax j hj').lt_or_eq
  · exact (turn_trans (hmono hij) (hmono h) (hmono hxy) (hC i hi' j hj' x hx hij h) (key j hj' h)).1
  · exact key i hi' hij

lemma two {S : Finset ι} (h : 1 < S.card) : ∃ C ⊆ S, C.card = 2 ∧ IsCup P C := by
  obtain ⟨C, hCS, hC⟩ := exists_subset_card_eq h
  exact ⟨C, hCS, hC, fun i hi j hj k hk hij hjk =>
    (hC.not_gt (two_lt_card.2 ⟨i, hi, j, hj, k, hk, hij.ne, (hij.trans hjk).ne, hjk.ne⟩)).elim⟩

lemma es (hmono : StrictMono fun i => (P i).1)
    (hgp : ∀ i j k, i < j → j < k → turn (P i) (P j) (P k) ≠ 0) (r : ℕ) :
    ∀ s, ∀ S : Finset ι, (r + s).choose r < S.card →
      (∃ C ⊆ S, C.card = r + 2 ∧ IsCup P C) ∨
      ∃ D ⊆ S, D.card = s + 2 ∧ IsCup (ι := ιᵒᵈ) (fun i => -P i) D := by
  induction r with
  | zero => exact fun s S h => .inl (two (by simpa using h))
  | succ r ihr =>
    intro s
    induction s with
    | zero => exact fun S h => .inr (two (ι := ιᵒᵈ) (by simpa using h : 1 < S.card))
    | succ s ihs =>
      intro S h
      classical
      let E := S.filter fun x => ∃ C ⊆ S, C.card = r + 2 ∧ IsCup P C ∧ x ∈ C ∧ ∀ z ∈ C, z ≤ x
      have hES : E ⊆ S := filter_subset _ _
      rw [show r + 1 + (s + 1) = r + (s + 1) + 1 by omega, Nat.choose_succ_succ'] at h
      rw [show r + 1 + s = r + (s + 1) by omega] at ihs
      by_cases hE : (r + (s + 1)).choose (r + 1) < E.card
      · obtain ⟨C, hCE, hC⟩ | ⟨D, hDE, hD, hDcap⟩ := ihs E hE
        · exact .inl ⟨C, hCE.trans hES, hC⟩
        obtain ⟨x, hx, hxmin⟩ := D.exists_min_image id (card_pos.1 (by omega))
        obtain ⟨hxS, C, hCS, hC, hCcup, hxC, hCmax⟩ := mem_filter.1 (hDE hx)
        obtain ⟨y, hy, hymin⟩ := (D.erase x).exists_min_image id
          (card_pos.1 (by simp [hx]; omega))
        obtain ⟨u, hu, humax⟩ := (C.erase x).exists_max_image id
          (card_pos.1 (by simp [hxC]; omega))
        obtain ⟨hyx, hyD⟩ := mem_erase.1 hy
        obtain ⟨hux, huC⟩ := mem_erase.1 hu
        replace hux := (hCmax u huC).lt_of_ne hux
        have hxy := (hxmin y hyD).lt_of_ne' hyx
        obtain h | h := (hgp u x y hux hxy).lt_or_gt
        · exact .inr ⟨insert u D, insert_subset (hCS huC) (hDE.trans hES),
            by rw [card_insert_of_notMem fun h => (hxmin u h).not_gt hux, hD],
            insert_max (ι := ιᵒᵈ) hmono.dual_left.neg hDcap hyD hx hxy hux hxmin
              (fun z hz h => hymin z (mem_erase.2 ⟨h.ne, hz⟩)) (by simp [turn] at h ⊢; linarith)⟩
        · exact .inl ⟨insert y C, insert_subset (hES (hDE hyD)) hCS,
            by rw [card_insert_of_notMem fun h => (hCmax y h).not_gt hxy, hC],
            insert_max hmono hCcup huC hxC hux hxy hCmax
              (fun z hz h => humax z (mem_erase.2 ⟨h.ne, hz⟩)) h⟩
      · obtain ⟨C, hCF, hC, hCcup⟩ | ⟨D, hDF, hD⟩ := ihr (s + 1) (S \ E)
          (by rw [card_sdiff_of_subset hES]; omega)
        · obtain ⟨x, hx, hxmax⟩ := C.exists_max_image id (card_pos.1 (by omega))
          exact ((mem_sdiff.1 (hCF hx)).2 (mem_filter.2
            ⟨sdiff_subset (hCF hx), C, hCF.trans sdiff_subset, hC, hCcup, hx, hxmax⟩)).elim
        · exact .inr ⟨D, hDF.trans sdiff_subset, hD⟩

end

end OMA.P_Erdos107_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R1.H1 := by
  intro r s P hmono hgp
  obtain ⟨C, -, hC⟩ | ⟨D, -, hD, h⟩ := OMA.P_Erdos107_R2_H2_R1_H1.es hmono hgp r s .univ (by simp)
  · exact .inl ⟨C, hC⟩
  refine .inr ⟨D, hD, fun i hi j hj k hk hij hjk => ?_⟩
  have := h k hk j hj i hi hjk hij
  simp [OMA.P_Erdos107_R2_H2_R1_H1.turn] at this
  linarith
