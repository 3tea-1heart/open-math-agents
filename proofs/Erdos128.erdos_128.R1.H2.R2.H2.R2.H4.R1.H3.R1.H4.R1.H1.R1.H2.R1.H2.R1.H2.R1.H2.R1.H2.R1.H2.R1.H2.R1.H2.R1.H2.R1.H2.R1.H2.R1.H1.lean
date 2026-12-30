import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Take a pivot with quota zero and count the edges among the selected full classes. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G Z q T
  dsimp only
  intro hq bound f hf M p hp
  let S := Finset.univ.filter (fun x => x ∉ Z ∧ f x ∈ M)
  change S.card = q → _
  intro hS
  let B (i : Fin 4) := Finset.univ.filter (fun x => x ∉ Z ∧ f x = i)
  let F := M.filter fun i => 0 < (B i).card
  have hpF : p ∉ F := fun h => hp (Finset.mem_filter.mp h).1
  have hpos (i : Fin 4) (hi : i ∈ F) : 0 < (B i).card := (Finset.mem_filter.mp hi).2
  have hmap (x : V) (hx : x ∈ S) : f x ∈ F := by
    have hs := (Finset.mem_filter.mp hx).2
    have hb : x ∈ B (f x) := by simp [B, hs.1]
    exact Finset.mem_filter.mpr ⟨hs.2, Finset.card_pos.mpr ⟨x, hb⟩⟩
  have hfiber (i : Fin 4) (hi : i ∈ F) : S.filter (fun x => f x = i) = B i := by
    have hm := (Finset.mem_filter.mp hi).1
    ext x
    simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hm⟩, h.2⟩⟩
  have hsum (w : V → ℕ) :
      (∑ i ∈ F, ∑ x ∈ B i, w x) = ∑ x ∈ S, w x := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap w]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfiber i hi]
  have hc : (∑ i ∈ F, (B i).card) = q := by
    simpa only [← Finset.card_eq_sum_ones, hS] using hsum (fun _ => 1)
  have hF : F.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hS.symm ▸ hq)
    exact ⟨f x, hmap x hx⟩
  let C (i j : Fin 4) := ∑ x ∈ B i, ((B j).filter (G.Adj x)).card
  let K := max 1 (B p).card
  have hK : 0 < K := by dsimp [K]; omega
  have hw := bound f hf F p hpF hF hpos hc.le
    (show q - (∑ i ∈ F, (B i).card) ≤ (B p).card by rw [hc, Nat.sub_self]; omega)
  change T * K ≤ ∑ i ∈ insert p F, ∑ j ∈ insert p F, C i j *
    (if i = p ∨ j = p then q - (∑ i ∈ F, (B i).card) else K) at hw
  rw [hc, Nat.sub_self, Finset.sum_insert hpF] at hw
  simp only [true_or, if_true, mul_zero, Finset.sum_const_zero, zero_add] at hw
  have hcancel :
      (∑ i ∈ F, ∑ j ∈ insert p F, C i j * (if i = p ∨ j = p then 0 else K)) =
        (∑ i ∈ F, ∑ j ∈ F, C i j) * K := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hne (j : Fin 4) (hj : j ∈ F) : j ≠ p :=
      fun he => hpF (he ▸ hj)
    rw [Finset.sum_insert hpF]
    simp only [or_true, if_true, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj => by simp [hne i hi, hne j hj]
  rw [hcancel] at hw
  have hbound : T ≤ ∑ i ∈ F, ∑ j ∈ F, C i j := Nat.le_of_mul_le_mul_right hw hK
  have hexpand : (∑ i ∈ F, ∑ j ∈ F, C i j) =
      ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    unfold C
    calc
      _ = ∑ i ∈ F, ∑ x ∈ B i, ∑ j ∈ F, ((B j).filter (G.Adj x)).card := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ x ∈ S, ∑ j ∈ F, ((B j).filter (G.Adj x)).card := hsum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        simpa only [Finset.card_filter] using hsum (fun y => if G.Adj x y then 1 else 0)
  let A : Set V := ↑S
  let J := G.induce A
  let instA : Fintype A := Fintype.ofFinite A
  have hdegree (x : A) : J.degree x = (S.filter (G.Adj x.val)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hfin : (Finset.univ.filter (J.Adj x)) = (S.filter (G.Adj x.val)).subtype (· ∈ A) := by
      ext y
      simp [J, A]
    rw [hfin, Finset.card_subtype]
    congr 1
    ext y
    simp [A, and_left_comm, and_comm]
  have hhandshake := J.sum_degrees_eq_twice_card_edges
  simp only [hdegree] at hhandshake
  have hsub : (∑ x ∈ S, (S.filter (G.Adj x)).card) =
      ∑ x : A, (S.filter (G.Adj x.val)).card :=
    Finset.sum_subtype (p := fun x => x ∈ A) (F := instA) S
      (fun _ => Iff.rfl) (fun x => (S.filter (G.Adj x)).card)
  have he : J.edgeSet.ncard = J.edgeFinset.card := by
    rw [← J.coe_edgeFinset, Set.ncard_coe_finset]
  change T ≤ 2 * J.edgeSet.ncard
  rw [he]
  exact hbound.trans (hexpand.trans (hsub.trans hhandshake)).le
