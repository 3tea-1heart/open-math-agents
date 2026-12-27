import OMAReductions.R_binary_q_fano_plane_R1

-- Step binary-q-fano-plane.R1.H1: hypothesis H1 of reduction binary-q-fano-plane.R1
-- Credit: @chrisneeley

open OMA.S_binary_q_fano_plane Finset

namespace QEDFano

open Classical

noncomputable def pts (W : Submodule (ZMod 2) Ambient) : Finset Ambient :=
  univ.filter (· ∈ W)

lemma mem_pts {W : Submodule (ZMod 2) Ambient} {x : Ambient} : x ∈ pts W ↔ x ∈ W := by
  simp [pts]

lemma card_pts (W : Submodule (ZMod 2) Ambient) :
    (pts W).card = 2 ^ Module.finrank (ZMod 2) W := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [Nat.card_eq_fintype_card, Nat.card_zmod] at h
  rw [← h, Fintype.card_subtype]
  rfl

noncomputable def pairs (W : Submodule (ZMod 2) Ambient) : Finset (Ambient × Ambient) :=
  ((pts W).erase 0).offDiag

lemma mem_pairs {W : Submodule (ZMod 2) Ambient} {p : Ambient × Ambient} :
    p ∈ pairs W ↔ (p.1 ≠ 0 ∧ p.1 ∈ W) ∧ (p.2 ≠ 0 ∧ p.2 ∈ W) ∧ p.1 ≠ p.2 := by
  simp [pairs, mem_pts]

lemma card_pairs (W : Submodule (ZMod 2) Ambient) :
    (pairs W).card = (2 ^ Module.finrank (ZMod 2) W - 1) * (2 ^ Module.finrank (ZMod 2) W - 1)
      - (2 ^ Module.finrank (ZMod 2) W - 1) := by
  rw [pairs, offDiag_card, card_erase_of_mem (mem_pts.2 W.zero_mem), card_pts]

lemma add_self (x : Ambient) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma four_subset {W : Submodule (ZMod 2) Ambient} {u v : Ambient}
    (hu : u ∈ W) (hv : v ∈ W) : ({0, u, v, u + v} : Finset Ambient) ⊆ pts W := by
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rw [mem_pts]
  rcases hx with rfl | rfl | rfl | rfl
  · exact W.zero_mem
  · exact hu
  · exact hv
  · exact W.add_mem hu hv

lemma card_four {u v : Ambient} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ({0, u, v, u + v} : Finset Ambient).card = 4 := by
  have h0 : u + v ≠ 0 := by
    intro h
    apply huv
    calc u = u + (u + v) := by rw [h, add_zero]
      _ = v := by rw [← add_assoc, add_self, zero_add]
  have h1 : u ≠ u + v := fun h => hv (by simpa using h)
  have h2 : v ≠ u + v := fun h => hu (by simpa using h)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simpa using h2
  · simp [huv, h1]
  · simp [hu.symm, hv.symm, h0.symm]

end QEDFano

open QEDFano

open Classical in
theorem OMA.solution : OMA.R_binary_q_fano_plane_R1.H1 := by
  intro blocks hcard hdim hinter L hL
  have hdisj : (blocks : Set (Submodule (ZMod 2) Ambient)).PairwiseDisjoint pairs := by
    intro P hP Q hQ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    rw [mem_pairs] at hp hq
    have hsub := four_subset (W := P ⊓ Q) ⟨hp.1.2, hq.1.2⟩ ⟨hp.2.1.2, hq.2.1.2⟩
    have hc := card_le_card hsub
    rw [card_four hp.1.1 hp.2.1.1 hp.2.2, card_pts] at hc
    have hle := hinter P hP Q hQ hPQ
    have : 2 ^ Module.finrank (ZMod 2) ↥(P ⊓ Q) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) Ambient) = 7 := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hcover : blocks.biUnion pairs = pairs ⊤ := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨P, -, hpP⟩ := mem_biUnion.1 hp
      rw [mem_pairs] at hpP ⊢
      exact ⟨⟨hpP.1.1, trivial⟩, ⟨hpP.2.1.1, trivial⟩, hpP.2.2⟩
    · rw [card_biUnion hdisj, sum_const_nat (m := 42), hcard, card_pairs, htop]
      · norm_num
      · intro P hP
        rw [card_pairs, hdim P hP]
        norm_num
  have hLne : (pairs L).Nonempty := by
    rw [← card_pos, card_pairs, hL]
    norm_num
  obtain ⟨p, hp⟩ := hLne
  rw [mem_pairs] at hp
  have hpt : p ∈ pairs ⊤ := mem_pairs.2 ⟨⟨hp.1.1, trivial⟩, ⟨hp.2.1.1, trivial⟩, hp.2.2⟩
  rw [← hcover, mem_biUnion] at hpt
  obtain ⟨P, hP, hpP⟩ := hpt
  rw [mem_pairs] at hpP
  have hLeq : ({0, p.1, p.2, p.1 + p.2} : Finset Ambient) = pts L :=
    eq_of_subset_of_card_le (four_subset hp.1.2 hp.2.1.2)
      (by rw [card_four hp.1.1 hp.2.1.1 hp.2.2, card_pts, hL]; norm_num)
  have hLP : L ≤ P := by
    intro x hx
    have : x ∈ pts P := four_subset hpP.1.2 hpP.2.1.2 (hLeq ▸ mem_pts.2 hx)
    exact mem_pts.1 this
  refine ⟨P, ⟨hP, hLP⟩, ?_⟩
  rintro Q ⟨hQ, hLQ⟩
  by_contra hne
  have hle := hinter Q hQ P hP hne
  have : Module.finrank (ZMod 2) L ≤ Module.finrank (ZMod 2) ↥(Q ⊓ P) :=
    Submodule.finrank_mono (le_inf hLQ hLP)
  omega
