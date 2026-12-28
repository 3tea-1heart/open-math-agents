import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2

/-!
# Proof of ReconstructionConjecture.edge_reconstruction_conjecture.R2.H1

Lovász's (1972) dense-half edge reconstruction theorem. `embCount S Y` counts the permutations of
the vertices carrying the edge set `S` into `Y`. It is an isomorphism invariant of `Y`, so Kelly's
double counting shows that edge-hypomorphic graphs agree on it for every proper subset `S` of the
edges of `G`. Inclusion-exclusion expresses the count for the complement of `Y` through the counts
for `Y`, and it vanishes for dense graphs, so the two counts for the full edge set agree as well.
-/

section

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V]

private noncomputable def embCount (S : Finset (Sym2 V)) (Y : SimpleGraph V) : ℕ :=
  #{π : Equiv.Perm V | ∀ e ∈ S, Sym2.map π e ∈ Y.edgeSet}

private lemma embCount_iso (S : Finset (Sym2 V)) {Y Z : SimpleGraph V} (φ : Y ≃g Z) :
    embCount S Y = embCount S Z :=
  card_equiv (Equiv.mulLeft φ.toEquiv) fun π => by
    simp [← φ.map_mem_edgeSet_iff, Sym2.map_map]

private lemma kelly_edge (S : Finset (Sym2 V)) (Y : SimpleGraph V) :
    ∑ e : Y.edgeSet, embCount S (Y.deleteEdges {↑e}) = embCount S Y * (#Y.edgeFinset - #S) := by
  have h (π : Equiv.Perm V) (e) : (∀ a ∈ S, Sym2.map π a ∈ (Y.deleteEdges {e}).edgeSet) ↔
      (∀ a ∈ S, Sym2.map π a ∈ Y.edgeSet) ∧ e ∉ S.image (Sym2.map π) := by
    simp [forall_and]
  rw [sum_set_coe (f := fun e => embCount S (Y.deleteEdges {e}))]
  simp only [embCount, card_filter, h, ite_and]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with hS
  · rw [← card_filter, filter_notMem_eq_sdiff, one_mul,
      card_sdiff_of_subset (image_subset_iff.2 (by simpa using hS)),
      card_image_of_injective _ (Sym2.map.injective π.injective)]
    congr!
  · simp

private lemma lovasz_ie (G Y : SimpleGraph V) :
    (embCount G.edgeFinset Yᶜ : ℤ) =
      ∑ S ∈ G.edgeFinset.powerset, (-1) ^ #S * (embCount S Y : ℤ) := by
  push_cast [embCount, card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have h : {S ∈ G.edgeFinset.powerset | ∀ e ∈ S, Sym2.map π e ∈ Y.edgeSet} =
      {e ∈ G.edgeFinset | Sym2.map π e ∈ Y.edgeSet}.powerset := by
    ext; simp [subset_iff, forall_and]
  rw [← sum_filter, h, sum_powerset_neg_one_pow_card]
  refine if_congr ?_ rfl rfl
  rw [filter_eq_empty_iff]
  refine forall₂_congr fun e he => ?_
  induction e using Sym2.ind
  simp at he
  simp [he.ne]

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2.H1 :=
by
  intro V _ G H hE ⟨σ, hσ⟩
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at hE
  have hm : #G.edgeFinset = #H.edgeFinset := by simpa [edgeFinset_card] using Fintype.card_congr σ
  have hz (Y Z : SimpleGraph V) (hY : #G.edgeFinset = #Y.edgeFinset) (hd : Disjoint Y Z) :
      embCount G.edgeFinset Z = 0 :=
    card_eq_zero.2 <| filter_eq_empty_iff.2 fun π _ h => by
      have h1 : #G.edgeFinset ≤ #Z.edgeFinset := card_le_card_of_injOn _
        (fun e he => mem_edgeFinset.2 (h e he)) (Sym2.map.injective π.injective).injOn
      have h2 := (Y ⊔ Z).card_edgeFinset_le_card_choose_two
      rw [edgeFinset_sup, card_union_of_disjoint (disjoint_edgeFinset.2 hd)] at h2
      omega
  have hproper (S) (hS : S ⊂ G.edgeFinset) : embCount S G = embCount S H := by
    refine Nat.mul_right_cancel (Nat.sub_pos_of_lt (card_lt_card hS)) ?_
    rw [← kelly_edge, hm, ← kelly_edge]
    exact Fintype.sum_equiv σ _ _ fun e => let ⟨φ⟩ := hσ e; embCount_iso S φ
  have h := sum_eq_single_of_mem
    (f := fun S => (-1 : ℤ) ^ #S * embCount S G - (-1) ^ #S * embCount S H) _
    (mem_powerset_self G.edgeFinset) fun S hS hne => by
      rw [hproper S ((mem_powerset.1 hS).ssubset_of_ne hne), sub_self]
  rw [sum_sub_distrib, ← lovasz_ie, ← lovasz_ie, hz G _ rfl disjoint_compl_right,
    hz H _ hm disjoint_compl_right, sub_self, ← mul_sub, eq_comm,
    mul_eq_zero, sub_eq_zero, Nat.cast_inj] at h
  have hG : 0 < embCount G.edgeFinset G := card_pos.2 ⟨1, by simp⟩
  rw [h.resolve_left (pow_ne_zero _ (by decide))] at hG
  obtain ⟨π, hπ⟩ := card_pos.1 hG
  have hi : G.edgeFinset.image (Sym2.map π) = H.edgeFinset := eq_of_subset_of_card_le
    (image_subset_iff.2 (by simpa using (mem_filter.1 hπ).2))
    (by rw [card_image_of_injective _ (Sym2.map.injective π.injective), hm])
  refine ⟨⟨π, fun {u v} => ?_⟩⟩
  simpa [hi] using (Sym2.map.injective π.injective).mem_finset_image (s := G.edgeFinset)
    (a := s(u, v))

end
