import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Proof of the Ramsey bound R(3, 5) ≤ 14 via R(3, 3) ≤ 6 and R(3, 4) ≤ 9. -/

open SimpleGraph RamseyNumbers Finset OMA.Ramsey55

private lemma cliqueFree_two_no_adj {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (h2 : H.CliqueFree 2) {x y : V} (hxy : H.Adj x y) : False := by
  refine h2 {x, y} ⟨?_, Finset.card_pair (H.ne_of_adj hxy)⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact hxy
  · exact hxy.symm
  · exact (hab rfl).elim

private lemma triangleFree_degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 3) (hI : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  classical
  let H := G.induce (G.neighborSet v)
  have h2 : H.CliqueFree 2 := neighbor_cliqueFree G v hK
  have hIc : Hᶜ.CliqueFree k := neighbor_compl_cliqueFree G v hI
  by_contra! hge
  have hcard : k ≤ (Finset.univ : Finset (G.neighborSet v)).card := by
    rw [Finset.card_univ, SimpleGraph.card_neighborSet_eq_degree]
    exact hge
  obtain ⟨s, -, hsCard⟩ := Finset.exists_subset_card_eq hcard
  refine hIc s ⟨?_, hsCard⟩
  intro x _ y _ hxy
  exact ⟨hxy, fun hadj => cliqueFree_two_no_adj H h2 hadj⟩

private lemma ramsey_symm {m k l : ℕ} (hr : IsGraphRamsey m k l) : IsGraphRamsey m l k :=
  fun H ⟨hA, hB⟩ => hr Hᶜ ⟨hB, by simpa using hA⟩

private lemma triangleFree_antidegree_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 3) (hI : Gᶜ.CliqueFree (k + 1)) (v : Fin n) :
    n - 1 - G.degree v < m := by
  classical
  have h1 : (Gᶜ.induce (Gᶜ.neighborSet v)).CliqueFree k := neighbor_cliqueFree Gᶜ v hI
  have h2 : (Gᶜ.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree 3 :=
    neighbor_compl_cliqueFree Gᶜ v (by simpa using hK)
  have h := card_lt_of_ramsey (ramsey_symm hr) _ h1 h2
  rw [card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at h
  exact h

private lemma ramsey33 : IsGraphRamsey 6 3 3 := by
  classical
  intro G ⟨hK, hI⟩
  have h1 : G.degree 0 < 3 := triangleFree_degree_lt G hK hI 0
  have h2 : Gᶜ.degree 0 < 3 := triangleFree_degree_lt Gᶜ hI (by simpa using hK) 0
  rw [G.degree_compl, Fintype.card_fin] at h2
  omega

private lemma ramsey34 : IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨hK, hI⟩
  have hdeg : ∀ v : Fin 9, G.degree v = 3 := by
    intro v
    have h1 : G.degree v < 4 := triangleFree_degree_lt G hK hI v
    have h2 : 9 - 1 - G.degree v < 6 := triangleFree_antidegree_lt ramsey33 G hK hI v
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdeg] at hsum
  omega

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1.H1 := by
  classical
  intro G ⟨hK, hI⟩
  have h1 : G.degree 0 < 5 := triangleFree_degree_lt G hK hI 0
  have h2 : 14 - 1 - G.degree 0 < 9 := triangleFree_antidegree_lt ramsey34 G hK hI 0
  omega
