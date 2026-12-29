import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1

/-! Proof of RamseyNumbers.ramsey_number_five_five_upper_bound.R1.H1.R1.H2:
IsGraphRamsey 18 4 4 via classical Greenwood-Gleason bounds R(3,3) <= 6, R(3,4) <= 9, R(4,4) <= 18. -/

namespace OMA.P_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1_H2

open Finset SimpleGraph RamseyNumbers

private lemma ramsey_symm {n k l : ℕ} (h : IsGraphRamsey n k l) : IsGraphRamsey n l k := by
  intro G ⟨hK, hI⟩
  exact h Gᶜ ⟨hI, by simpa using hK⟩

private lemma ramsey_two_left (l : ℕ) : IsGraphRamsey l 2 l := by
  intro G ⟨hK, hI⟩
  apply hI Finset.univ
  refine ⟨?_, by simp⟩
  intro u _ v _ huv
  rw [SimpleGraph.compl_adj]
  refine ⟨huv, fun hadj => ?_⟩
  apply hK {u, v}
  refine ⟨?_, Finset.card_pair huv⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact hadj
  · exact hadj.symm
  · exact absurd rfl hab

private lemma ramsey_step {m n k l : ℕ} (hm0 : 0 < m) (hn0 : 0 < n)
    (hm : IsGraphRamsey m k (l + 1)) (hn : IsGraphRamsey n (k + 1) l) :
    IsGraphRamsey (m + n) (k + 1) (l + 1) := by
  classical
  intro G ⟨hK, hI⟩
  let v : Fin (m + n) := ⟨0, by omega⟩
  have h1 := OMA.Ramsey55.card_lt_of_ramsey hm _
    (OMA.Ramsey55.neighbor_cliqueFree G v hK)
    (OMA.Ramsey55.neighbor_compl_cliqueFree G v hI)
  have h2 := OMA.Ramsey55.card_lt_of_ramsey (ramsey_symm hn) _
    (OMA.Ramsey55.neighbor_cliqueFree Gᶜ v hI)
    (OMA.Ramsey55.neighbor_compl_cliqueFree Gᶜ v (by simpa using hK))
  rw [card_neighborSet_eq_degree] at h1 h2
  rw [G.degree_compl, Fintype.card_fin] at h2
  omega

private lemma ramsey_3_3 : IsGraphRamsey 6 3 3 :=
  ramsey_step (by omega) (by omega) (ramsey_two_left 3) (ramsey_symm (ramsey_two_left 3))

private lemma ramsey_3_4 : IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨hK, hI⟩
  have hdeg : ∀ v : Fin 9, G.degree v = 3 := by
    intro v
    have h1 := OMA.Ramsey55.card_lt_of_ramsey (ramsey_two_left 4) _
      (OMA.Ramsey55.neighbor_cliqueFree G v hK)
      (OMA.Ramsey55.neighbor_compl_cliqueFree G v hI)
    have h2 := OMA.Ramsey55.card_lt_of_ramsey ramsey_3_3 _
      (OMA.Ramsey55.neighbor_cliqueFree Gᶜ v hI)
      (OMA.Ramsey55.neighbor_compl_cliqueFree Gᶜ v (by simpa using hK))
    rw [card_neighborSet_eq_degree] at h1 h2
    rw [G.degree_compl, Fintype.card_fin] at h2
    omega
  have hp := G.even_card_odd_degree_vertices
  have hf : (Finset.univ.filter fun v => Odd (G.degree v)) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg v]
    decide
  rw [hf, Finset.card_univ, Fintype.card_fin] at hp
  obtain ⟨k, hk⟩ := hp
  omega

theorem solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1.H2 :=
  ramsey_step (by omega) (by omega) ramsey_3_4 (ramsey_symm ramsey_3_4)

end OMA.P_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1_H2

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1.H2 :=
  OMA.P_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1_H2.solution
