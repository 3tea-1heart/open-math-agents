import OMAReductions.R_arxiv_2504_19201_R1_H2_R2_H2_R1

-- Credit: @ordinarybob

/-!
A proper 3-edge-colouring of a 3-regular incidence system yields a 5-cycle double cover
in both boundary states at zero cost on layer 0:
- For `t = true`, reindex colours so `c a = 0`, and set layer `0` to colours `{0, 1}`,
  layer `1` to `{0, 2}`, layer `2` to `{1, 2}`, and layers `3, 4` to empty.
- For `t = false`, reindex colours so `c a = 0`, and set layer `0` to colours `{1, 2}`,
  layer `1` to `{0, 1}`, layer `2` to `{0, 2}`, and layers `3, 4` to empty.
Every vertex `v ∈ V` sees each of the three colours once, so every layer meets `I v` in
`0` or `2` edges, layer `0` always meets `I v` in `2` edges (giving cost `0`), and every
edge `e ∈ E` lies in exactly `2` layers.
-/

namespace OMA.P_arxiv_2504_19201_R1_H2_R2_H2_R1_H2

open scoped Classical

private def layerHas (t : Bool) (i : Fin 5) (k : Fin 3) : Bool :=
  match t, i.val, k.val with
  | true,  0, 0 => true
  | true,  0, 1 => true
  | true,  1, 0 => true
  | true,  1, 2 => true
  | true,  2, 1 => true
  | true,  2, 2 => true
  | false, 0, 1 => true
  | false, 0, 2 => true
  | false, 1, 0 => true
  | false, 1, 1 => true
  | false, 2, 0 => true
  | false, 2, 2 => true
  | _,     _, _ => false

private lemma layerHas_card_i (t : Bool) (k : Fin 3) :
    (Finset.univ.filter fun i : Fin 5 => layerHas t i k = true).card = 2 := by
  revert t k
  decide

private lemma layerHas_card_k_even (t : Bool) (i : Fin 5) :
    Even (Finset.univ.filter fun k : Fin 3 => layerHas t i k = true).card := by
  revert t i
  decide

private lemma layerHas_card_k_zero (t : Bool) :
    (Finset.univ.filter fun k : Fin 3 => layerHas t 0 k = true).card = 2 := by
  revert t
  decide

private lemma layerHas_zero_iff (t : Bool) (i : Fin 5) :
    layerHas t i 0 = true ↔ i = 1 ∨ i = (if t then 0 else 2) := by
  revert t i
  decide

end OMA.P_arxiv_2504_19201_R1_H2_R2_H2_R1_H2

open OMA.P_arxiv_2504_19201_R1_H2_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2504_19201_R1_H2_R2_H2_R1.H2 := by
  classical
  intro n m V E I a ha hIE hI3 ⟨c, hc⟩
  let c' : Fin m → Fin 3 := fun e => c e - c a
  have hc'_a : c' a = 0 := sub_self (c a)
  have hc'_inj : ∀ v ∈ V, Set.InjOn c' (I v) := by
    intro v hv x hx y hy hxy
    apply hc v hv hx hy
    exact sub_left_inj.mp hxy
  have hc'_bij : ∀ v ∈ V, Set.BijOn c' (I v) Set.univ := by
    intro v hv
    have hinj := hc'_inj v hv
    have hfin : (I v).Finite := Set.toFinite (I v)
    have hcard_img : (c' '' I v).ncard = 3 := by
      rw [Set.InjOn.ncard_image hinj, hI3 v hv]
    have hsub : c' '' I v ⊆ (Set.univ : Set (Fin 3)) := Set.subset_univ _
    have hcard_univ : (Set.univ : Set (Fin 3)).ncard = 3 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have heq : c' '' I v = Set.univ :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    exact ⟨fun _ _ => Set.mem_univ _, hinj, by intro k _; rw [heq]; trivial⟩
  let D : Bool → Fin 5 → Set (Fin m) :=
    fun t i => {e | e ∈ E ∧ layerHas t i (c' e) = true}
  have h_inter_card : ∀ t i, ∀ v ∈ V,
      (I v ∩ D t i).ncard =
        (Finset.univ.filter fun k : Fin 3 => layerHas t i k = true).card := by
    intro t i v hv
    let K : Set (Fin 3) := {k : Fin 3 | layerHas t i k = true}
    have hbij : Set.BijOn c' (I v ∩ D t i) K := by
      refine ⟨?_, (hc'_inj v hv).mono Set.inter_subset_left, ?_⟩
      · intro e ⟨_, _, hlay⟩
        exact hlay
      · intro k hk
        obtain ⟨e, heI, hce⟩ := (hc'_bij v hv).2.2 (Set.mem_univ k)
        refine ⟨e, ⟨heI, hIE v hv heI, ?_⟩, hce⟩
        change layerHas t i k = true at hk
        simpa [hce] using hk
    rw [hbij.ncard_eq]
    have hK : K = ↑(Finset.univ.filter fun k : Fin 3 => layerHas t i k = true) := by
      ext k
      simp [K]
    rw [hK, Set.ncard_coe_finset]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i e he
    exact he.1
  · intro t i v hv
    rw [h_inter_card t i v hv]
    exact layerHas_card_k_even t i
  · intro t e he
    have hset : {i : Fin 5 | e ∈ D t i} =
        ↑(Finset.univ.filter fun i : Fin 5 => layerHas t i (c' e) = true) := by
      ext i
      simp [D, he]
    rw [hset, Set.ncard_coe_finset]
    exact layerHas_card_i t (c' e)
  · intro t i
    simp [D, ha, hc'_a, layerHas_zero_iff]
  · have hzero : ∀ t, {v | v ∈ V ∧ (I v ∩ D t 0).ncard = 0} = ∅ := by
      intro t
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hv
      rw [h_inter_card t 0 v hv, layerHas_card_k_zero t]
      omega
    rw [hzero false, hzero true]
    simp
