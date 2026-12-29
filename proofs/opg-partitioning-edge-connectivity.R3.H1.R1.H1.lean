import OMAReductions.R_opg_partitioning_edge_connectivity_R3_H1_R1

-- Step opg-partitioning-edge-connectivity.R3.H1.R1.H1: hypothesis H1 of reduction opg-partitioning-edge-connectivity.R3.H1.R1
-- Credit: @benfavre
-- Proof via Tutte-Nash-Williams tree packing (k = 2): every 4-edge-connected multigraph has two edge-disjoint spanning trees.

open OMA.S_opg_partitioning_edge_connectivity
open OMA.R_opg_partitioning_edge_connectivity_R3_H1_R1
open scoped Classical

namespace OpgPartEdgeConnR3H1R1H1

section Graph

variable {V E : Type}

private lemma exists_mk (z : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = z :=
  Quot.inductionOn z fun p => ⟨p, rfl⟩

private noncomputable def ep (ends : E → Sym2 V) (e : E) : V × V :=
  Classical.choose (exists_mk (ends e))

private lemma ep_eq (ends : E → Sym2 V) (e : E) :
    s((ep ends e).1, (ep ends e).2) = ends e :=
  Classical.choose_spec (exists_mk (ends e))

private def Adj (ends : E → Sym2 V) (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, ends e = s(u, v)

def Reach (ends : E → Sym2 V) (F : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (Adj ends F) u v

private lemma adj_symm (ends : E → Sym2 V) (F : Finset E) {u v : V}
    (h : Adj ends F u v) : Adj ends F v u := by
  obtain ⟨e, he, heq⟩ := h
  exact ⟨e, he, heq.trans (Sym2.eq_swap)⟩

private lemma reach_refl (ends : E → Sym2 V) (F : Finset E) (u : V) :
    Reach ends F u u :=
  Relation.ReflTransGen.refl

private lemma reach_trans (ends : E → Sym2 V) (F : Finset E) {u v w : V}
    (h1 : Reach ends F u v) (h2 : Reach ends F v w) : Reach ends F u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma reach_symm (ends : E → Sym2 V) (F : Finset E) {u v : V}
    (h : Reach ends F u v) : Reach ends F v u := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head (adj_symm ends F step) ih

private lemma reach_mono (ends : E → Sym2 V) {F F' : Finset E} (hsub : F ⊆ F')
    {u v : V} (h : Reach ends F u v) : Reach ends F' u v := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he, heq⟩ := step
    exact .tail ih ⟨e, hsub he, heq⟩

private lemma reach_of_mem (ends : E → Sym2 V) {F : Finset E} {e : E} (he : e ∈ F) :
    Reach ends F (ep ends e).1 (ep ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, (ep_eq ends e).symm⟩

private lemma reach_insert_iff (ends : E → Sym2 V) (F : Finset E) (e : E) (x y : V) :
    Reach ends (insert e F) x y ↔
      Reach ends F x y ∨
        (Reach ends F x (ep ends e).1 ∧ Reach ends F (ep ends e).2 y) ∨
        (Reach ends F x (ep ends e).2 ∧ Reach ends F (ep ends e).1 y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (reach_refl ends F x)
    | @tail u v _ step ih =>
      obtain ⟨f, hf, hfeq⟩ := step
      rcases Finset.mem_insert.mp hf with rfl | hfF
      · have hpair : (u = (ep ends f).1 ∧ v = (ep ends f).2) ∨
            (u = (ep ends f).2 ∧ v = (ep ends f).1) := by
          have := (ep_eq ends f).trans hfeq
          exact (Sym2.eq_iff.mp this).imp (fun h => ⟨h.1.symm, h.2.symm⟩)
            (fun h => ⟨h.2.symm, h.1.symm⟩)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, reach_refl ends F _⟩)
          · exact Or.inr (Or.inl ⟨h1, reach_refl ends F _⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, reach_refl ends F _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, reach_refl ends F _⟩)
      · have huv : Reach ends F u v := Relation.ReflTransGen.single ⟨f, hfF, hfeq⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (reach_trans ends F h1 huv)
        · exact Or.inr (Or.inl ⟨h1, reach_trans ends F h2 huv⟩)
        · exact Or.inr (Or.inr ⟨h1, reach_trans ends F h2 huv⟩)
  · intro h
    have hsub : F ⊆ insert e F := Finset.subset_insert e F
    have he12 : Reach ends (insert e F) (ep ends e).1 (ep ends e).2 :=
      reach_of_mem ends (Finset.mem_insert_self e F)
    have he21 : Reach ends (insert e F) (ep ends e).2 (ep ends e).1 :=
      reach_symm ends _ he12
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact reach_mono ends hsub h1
    · exact reach_trans ends _ (reach_mono ends hsub h1)
        (reach_trans ends _ he12 (reach_mono ends hsub h2))
    · exact reach_trans ends _ (reach_mono ends hsub h1)
        (reach_trans ends _ he21 (reach_mono ends hsub h2))

private lemma reach_of_edges_reach (ends : E → Sym2 V) {F F' : Finset E}
    (h : ∀ e ∈ F, Reach ends F' (ep ends e).1 (ep ends e).2)
    {u v : V} (huv : Reach ends F u v) : Reach ends F' u v := by
  induction huv with
  | refl => exact reach_refl ends F' u
  | @tail a b _ step ih =>
    obtain ⟨e, he, heq⟩ := step
    have hpair : (a = (ep ends e).1 ∧ b = (ep ends e).2) ∨
        (a = (ep ends e).2 ∧ b = (ep ends e).1) := by
      have := (ep_eq ends e).trans heq
      exact (Sym2.eq_iff.mp this).imp (fun h => ⟨h.1.symm, h.2.symm⟩)
        (fun h => ⟨h.2.symm, h.1.symm⟩)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact reach_trans ends F' ih (h e he)
    · exact reach_trans ends F' ih (reach_symm ends F' (h e he))

private def IsForest (ends : E → Sym2 V) (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ Reach ends (F.erase e) (ep ends e).1 (ep ends e).2

private lemma isForest_empty (ends : E → Sym2 V) : IsForest ends ∅ := by
  intro e he
  exact (Finset.notMem_empty e he).elim

private lemma isForest_subset (ends : E → Sym2 V) {F F' : Finset E}
    (hsub : F' ⊆ F) (hF : IsForest ends F) : IsForest ends F' := by
  intro e he hreach
  exact hF e (hsub he) (reach_mono ends (Finset.erase_subset_erase e hsub) hreach)

private lemma isForest_insert (ends : E → Sym2 V) {F : Finset E} {e : E}
    (hF : IsForest ends F) (heF : e ∉ F)
    (hnot : ¬ Reach ends F (ep ends e).1 (ep ends e).2) :
    IsForest ends (insert e F) := by
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl | hfF
  · rw [Finset.erase_insert heF]
    exact hnot
  · have hfe : f ≠ e := fun h => heF (h ▸ hfF)
    rw [Finset.erase_insert_of_ne hfe.symm]
    intro hreach
    rcases (reach_insert_iff ends (F.erase f) e _ _).mp hreach with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hF f hfF h1
    · have hsub : F.erase f ⊆ F := Finset.erase_subset f F
      exact hnot (reach_trans ends F
        (reach_symm ends F (reach_mono ends hsub h1))
        (reach_trans ends F (reach_of_mem ends hfF) (reach_symm ends F (reach_mono ends hsub h2))))
    · have hsub : F.erase f ⊆ F := Finset.erase_subset f F
      exact hnot (reach_trans ends F
        (reach_mono ends hsub h2)
        (reach_trans ends F (reach_symm ends F (reach_of_mem ends hfF))
          (reach_mono ends hsub h1)))

private lemma isForest_swap (ends : E → Sym2 V) {F : Finset E} {f e : E}
    (hF : IsForest ends F) (heF : e ∉ F)
    (hnot : ¬ Reach ends (F.erase f) (ep ends e).1 (ep ends e).2) :
    IsForest ends (insert e (F.erase f)) :=
  isForest_insert ends (isForest_subset ends (Finset.erase_subset f F) hF)
    (fun h => heF (Finset.mem_of_mem_erase h)) hnot

private lemma reach_swap_iff (ends : E → Sym2 V) {F : Finset E} {f e : E}
    (hfF : f ∈ F)
    (hre : Reach ends F (ep ends e).1 (ep ends e).2)
    (hnot : ¬ Reach ends (F.erase f) (ep ends e).1 (ep ends e).2)
    (x y : V) :
    Reach ends (insert e (F.erase f)) x y ↔ Reach ends F x y := by
  have hF_eq : insert f (F.erase f) = F := Finset.insert_erase hfF
  have hre' : Reach ends (insert f (F.erase f)) (ep ends e).1 (ep ends e).2 := by
    rwa [hF_eq]
  have hf_in_F' : Reach ends (insert e (F.erase f)) (ep ends f).1 (ep ends f).2 := by
    have hsub : F.erase f ⊆ insert e (F.erase f) := Finset.subset_insert e _
    have he12 : Reach ends (insert e (F.erase f)) (ep ends e).1 (ep ends e).2 :=
      reach_of_mem ends (Finset.mem_insert_self e _)
    rcases (reach_insert_iff ends (F.erase f) f _ _).mp hre' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hnot h1).elim
    · exact reach_trans ends _
        (reach_symm ends _ (reach_mono ends hsub h1))
        (reach_trans ends _ he12 (reach_symm ends _ (reach_mono ends hsub h2)))
    · exact reach_trans ends _
        (reach_mono ends hsub h2)
        (reach_trans ends _ (reach_symm ends _ he12) (reach_mono ends hsub h1))
  constructor
  · apply reach_of_edges_reach ends
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact hre
    · exact reach_of_mem ends (Finset.mem_of_mem_erase hg')
  · apply reach_of_edges_reach ends
    intro g hg
    by_cases hgf : g = f
    · subst hgf; exact hf_in_F'
    · exact reach_of_mem ends (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hg⟩))

private lemma not_reach_erase_swap (ends : E → Sym2 V) {F : Finset E} {f g e h : E}
    (hnot_h : ¬ Reach ends (F.erase g) (ep ends h).1 (ep ends h).2)
    (hno_sc : Reach ends (F.erase g) (ep ends e).1 (ep ends e).2) :
    ¬ Reach ends ((insert e (F.erase f)).erase g) (ep ends h).1 (ep ends h).2 := by
  intro hreach
  have hsub : (insert e (F.erase f)).erase g ⊆ insert e (F.erase g) := by
    intro x hx
    obtain ⟨hxg, hx'⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp hx' with rfl | hx''
    · exact Finset.mem_insert_self x _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxg, Finset.mem_of_mem_erase hx''⟩)
  have hreach' := reach_mono ends hsub hreach
  rcases (reach_insert_iff ends (F.erase g) e _ _).mp hreach' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hnot_h h1
  · exact hnot_h (reach_trans ends _ h1 (reach_trans ends _ hno_sc h2))
  · exact hnot_h (reach_trans ends _ h1 (reach_trans ends _ (reach_symm ends _ hno_sc) h2))

private lemma reach_of_bridges_mem (ends : E → Sym2 V) {F H : Finset E}
    (hsub : H ⊆ F) (hF : IsForest ends F) {u v : V}
    (huv : Reach ends F u v)
    (hbr : ∀ f ∈ F, ¬ Reach ends (F.erase f) u v → f ∈ H) :
    Reach ends H u v := by
  suffices ∀ n : ℕ, ∀ F : Finset E, H ⊆ F → IsForest ends F → (F \ H).card = n →
      Reach ends F u v → (∀ f ∈ F, ¬ Reach ends (F.erase f) u v → f ∈ H) →
      Reach ends H u v by
    exact this (F \ H).card F hsub hF rfl huv hbr
  intro n
  induction n with
  | zero =>
    intro F hsub _ hcard huv _
    have hEq : F = H := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx
      by_contra hxH
      have : x ∈ F \ H := Finset.mem_sdiff.mpr ⟨hx, hxH⟩
      have hpos : 0 < (F \ H).card := Finset.card_pos.mpr ⟨x, this⟩
      omega
    rwa [← hEq]
  | succ k ih =>
    intro F hsub hF hcard huv hbr
    have hpos : 0 < (F \ H).card := by omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    obtain ⟨hfF, hfH⟩ := Finset.mem_sdiff.mp hf
    have huv' : Reach ends (F.erase f) u v := by
      by_contra hnot
      exact hfH (hbr f hfF hnot)
    have hsub' : H ⊆ F.erase f := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxf => hfH (hxf ▸ hx), hsub hx⟩
    have hF' : IsForest ends (F.erase f) :=
      isForest_subset ends (Finset.erase_subset f F) hF
    have hcard' : (F.erase f \ H).card = k := by
      have : F.erase f \ H = (F \ H).erase f := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hf]
      omega
    apply ih (F.erase f) hsub' hF' hcard' huv'
    intro g hgF' hnotg'
    apply hbr g (Finset.mem_of_mem_erase hgF')
    intro hreachg
    have hfg : f ≠ g := (Finset.mem_erase.mp hgF').1.symm
    have hFgeq : insert f ((F.erase f).erase g) = F.erase g := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hxg, _, hxF⟩)
        · exact ⟨hfg, hfF⟩
        · exact ⟨hxg, hxF⟩
      · rintro ⟨hxg, hxF⟩
        by_cases hxf : x = f
        · exact Or.inl hxf
        · exact Or.inr ⟨hxg, hxf, hxF⟩
    rw [← hFgeq] at hreachg
    rcases (reach_insert_iff ends ((F.erase f).erase g) f u v).mp hreachg with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnotg' h1
    · have hsubfg : (F.erase f).erase g ⊆ F.erase f := Finset.erase_subset g _
      exact hF f hfF (reach_trans ends _
        (reach_symm ends _ (reach_mono ends hsubfg h1))
        (reach_trans ends _ huv' (reach_symm ends _ (reach_mono ends hsubfg h2))))
    · have hsubfg : (F.erase f).erase g ⊆ F.erase f := Finset.erase_subset g _
      exact hF f hfF (reach_trans ends _
        (reach_mono ends hsubfg h2)
        (reach_trans ends _ (reach_symm ends _ huv') (reach_mono ends hsubfg h1)))

section Comp
variable [Fintype V]

private noncomputable def comp (ends : E → Sym2 V) (F : Finset E) (x : V) : Finset V :=
  Finset.univ.filter fun y => Reach ends F x y

private noncomputable def comps (ends : E → Sym2 V) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (comp ends F)

private lemma mem_comp_iff (ends : E → Sym2 V) (F : Finset E) (x y : V) :
    y ∈ comp ends F x ↔ Reach ends F x y := by
  simp [comp]

private lemma mem_comp_self (ends : E → Sym2 V) (F : Finset E) (x : V) :
    x ∈ comp ends F x :=
  (mem_comp_iff ends F x x).mpr (reach_refl ends F x)

private lemma comp_eq_of_reach (ends : E → Sym2 V) (F : Finset E) {x y : V}
    (h : Reach ends F x y) : comp ends F x = comp ends F y := by
  ext z
  simp only [mem_comp_iff]
  exact ⟨fun hxz => reach_trans ends F (reach_symm ends F h) hxz,
    fun hyz => reach_trans ends F h hyz⟩

private lemma comp_eq_iff (ends : E → Sym2 V) (F : Finset E) (x y : V) :
    comp ends F x = comp ends F y ↔ Reach ends F x y := by
  constructor
  · intro h
    have : y ∈ comp ends F x := h ▸ mem_comp_self ends F y
    exact (mem_comp_iff ends F x y).mp this
  · exact comp_eq_of_reach ends F

private lemma comps_card_pos (ends : E → Sym2 V) (F : Finset E) [Nonempty V] :
    0 < (comps ends F).card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.mpr ⟨comp ends F v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩

private lemma comps_card_mono (ends : E → Sym2 V) {F F' : Finset E} (hsub : F ⊆ F') :
    (comps ends F').card ≤ (comps ends F).card := by
  let f : Finset V → Finset V := fun D =>
    if h : D.Nonempty then comp ends F' (Classical.choose h) else ∅
  have hsurj : comps ends F' ⊆ (comps ends F).image f := by
    intro D hD
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
    refine Finset.mem_image.mpr ⟨comp ends F x,
      Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
    have hne : (comp ends F x).Nonempty := ⟨x, mem_comp_self ends F x⟩
    simp only [f, hne, ↓reduceDIte]
    have hmem : Classical.choose hne ∈ comp ends F x := Classical.choose_spec hne
    have hrx : Reach ends F x (Classical.choose hne) := (mem_comp_iff ends F x _).mp hmem
    exact comp_eq_of_reach ends F' (reach_symm ends F' (reach_mono ends hsub hrx))
  exact (Finset.card_le_card hsurj).trans Finset.card_image_le

private lemma card_add_comps_eq_card (ends : E → Sym2 V) (F : Finset E)
    (hF : IsForest ends F) :
    F.card + (comps ends F).card = Fintype.card V := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_add]
    have hinj : Function.Injective (comp ends (∅ : Finset E)) := by
      intro x y hxy
      have hreach : Reach ends ∅ x y := (comp_eq_iff ends ∅ x y).mp hxy
      cases hreach with
      | refl => rfl
      | tail _ step =>
        obtain ⟨e, he, _⟩ := step
        exact (Finset.notMem_empty e he).elim
    rw [comps, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  | @insert e F heF ih =>
    have hF' : IsForest ends F := isForest_subset ends (Finset.subset_insert e F) hF
    have hnot : ¬ Reach ends F (ep ends e).1 (ep ends e).2 := by
      have h := hF e (Finset.mem_insert_self e F)
      rwa [Finset.erase_insert heF] at h
    set C1 := comp ends F (ep ends e).1
    set C2 := comp ends F (ep ends e).2
    have hC1_mem : C1 ∈ comps ends F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hC2_mem : C2 ∈ comps ends F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hC12_ne : C1 ≠ C2 := fun h => hnot ((comp_eq_iff ends F _ _).mp h)
    have hcomp_ins (x : V) :
        comp ends (insert e F) x =
          if x ∈ C1 ∪ C2 then C1 ∪ C2 else comp ends F x := by
      ext y
      by_cases hx : x ∈ C1 ∪ C2
      · rw [if_pos hx, mem_comp_iff, reach_insert_iff]
        simp only [Finset.mem_union, mem_comp_iff, C1, C2] at hx ⊢
        constructor
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · rcases hx with hx1 | hx2
            · exact Or.inl (reach_trans ends F hx1 h)
            · exact Or.inr (reach_trans ends F hx2 h)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (hy1 | hy2)
          · rcases hx with hx1 | hx2
            · exact Or.inl (reach_trans ends F (reach_symm ends F hx1) hy1)
            · exact Or.inr (Or.inr ⟨reach_symm ends F hx2, hy1⟩)
          · rcases hx with hx1 | hx2
            · exact Or.inr (Or.inl ⟨reach_symm ends F hx1, hy2⟩)
            · exact Or.inl (reach_trans ends F (reach_symm ends F hx2) hy2)
      · rw [if_neg hx, mem_comp_iff, mem_comp_iff, reach_insert_iff]
        simp only [Finset.mem_union, mem_comp_iff, C1, C2, not_or] at hx
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact (hx.1 (reach_symm ends F h1)).elim
          · exact (hx.2 (reach_symm ends F h1)).elim
        · exact Or.inl
    have hcomps_eq : comps ends (insert e F) =
        insert (C1 ∪ C2) (((comps ends F).erase C1).erase C2) := by
      ext D
      simp only [comps, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl⟩
        rw [hcomp_ins x]
        split_ifs with hx
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, ?_, x, rfl⟩
          · intro h
            exact hx (Finset.mem_union_right _ (h ▸ mem_comp_self ends F x))
          · intro h
            exact hx (Finset.mem_union_left _ (h ▸ mem_comp_self ends F x))
      · rintro (rfl | ⟨hDC2, hDC1, x, rfl⟩)
        · refine ⟨(ep ends e).1, ?_⟩
          rw [hcomp_ins, if_pos (Finset.mem_union_left _ (mem_comp_self ends F _))]
        · refine ⟨x, ?_⟩
          rw [hcomp_ins, if_neg]
          intro hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact hDC1 (comp_eq_of_reach ends F (reach_symm ends F ((mem_comp_iff ends F _ _).mp hx1)))
          · exact hDC2 (comp_eq_of_reach ends F (reach_symm ends F ((mem_comp_iff ends F _ _).mp hx2)))
    have hnotmem : C1 ∪ C2 ∉ ((comps ends F).erase C1).erase C2 := by
      intro h
      obtain ⟨_, hmem1⟩ := Finset.mem_erase.mp h
      obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp hmem1
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      have hx1 : (ep ends e).1 ∈ comp ends F x :=
        hx.symm ▸ Finset.mem_union_left _ (mem_comp_self ends F _)
      have hCx : comp ends F x = C1 :=
        comp_eq_of_reach ends F ((mem_comp_iff ends F _ _).mp hx1)
      exact hne1 (hx.symm.trans hCx)
    have hC2_in : C2 ∈ (comps ends F).erase C1 :=
      Finset.mem_erase.mpr ⟨hC12_ne.symm, hC2_mem⟩
    have hcard_comps : (comps ends (insert e F)).card + 1 = (comps ends F).card := by
      rw [hcomps_eq, Finset.card_insert_of_notMem hnotmem,
        Finset.card_erase_of_mem hC2_in, Finset.card_erase_of_mem hC1_mem]
      have h2 : 2 ≤ (comps ends F).card := by
        have hsub2 : ({C1, C2} : Finset (Finset V)) ⊆ comps ends F := by
          intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD'
          · exact hC1_mem
          · rw [Finset.mem_singleton.mp hD']; exact hC2_mem
        have hc := Finset.card_le_card hsub2
        rwa [Finset.card_pair hC12_ne] at hc
      omega
    rw [Finset.card_insert_of_notMem heF]
    have := ih hF'
    omega

end Comp

private def Step (ends : E → Sym2 V) (F1 F2 : Finset E) (f e : E) : Prop :=
  (f ∈ F1 ∧ e ∉ F1 ∧ Reach ends F1 (ep ends e).1 (ep ends e).2 ∧
      ¬ Reach ends (F1.erase f) (ep ends e).1 (ep ends e).2) ∨
  (f ∈ F2 ∧ e ∉ F2 ∧ Reach ends F2 (ep ends e).1 (ep ends e).2 ∧
      ¬ Reach ends (F2.erase f) (ep ends e).1 (ep ends e).2)

private def CanAug (ends : E → Sym2 V) (F1 F2 : Finset E) (e : E) : Prop :=
  (e ∉ F1 ∧ ¬ Reach ends F1 (ep ends e).1 (ep ends e).2) ∨
  (e ∉ F2 ∧ ¬ Reach ends F2 (ep ends e).1 (ep ends e).2)

private def Unused (F1 F2 : Finset E) (e : E) : Prop :=
  e ∉ F1 ∧ e ∉ F2

private def ValidPair (ends : E → Sym2 V) (F1 F2 : Finset E) : Prop :=
  Disjoint F1 F2 ∧ IsForest ends F1 ∧ IsForest ends F2

private def MaxPair (ends : E → Sym2 V) (F1 F2 : Finset E) : Prop :=
  ValidPair ends F1 F2 ∧
    ∀ G1 G2 : Finset E, ValidPair ends G1 G2 → G1.card + G2.card ≤ F1.card + F2.card

private inductive StepPath (R : E → E → Prop) (a : E) : E → ℕ → Prop
  | single : StepPath R a a 0
  | snoc {b c : E} {n : ℕ} : StepPath R a b n → R b c → StepPath R a c (n + 1)

private lemma stepPath_of_reflTransGen {R : E → E → Prop} {a b : E}
    (h : Relation.ReflTransGen R a b) : ∃ n, StepPath R a b n := by
  induction h with
  | refl => exact ⟨0, .single⟩
  | tail _ step ih =>
    obtain ⟨n, p⟩ := ih
    exact ⟨n + 1, .snoc p step⟩

private lemma maxPair_symm (ends : E → Sym2 V) {F1 F2 : Finset E}
    (h : MaxPair ends F1 F2) : MaxPair ends F2 F1 := by
  refine ⟨⟨h.1.1.symm, h.1.2.2, h.1.2.1⟩, fun G1 G2 hG => ?_⟩
  have := h.2 G2 G1 ⟨hG.1.symm, hG.2.2, hG.2.1⟩
  omega

private lemma step_symm (ends : E → Sym2 V) (F1 F2 : Finset E) (f e : E) :
    Step ends F1 F2 f e ↔ Step ends F2 F1 f e := Or.comm

private lemma canAug_symm (ends : E → Sym2 V) (F1 F2 : Finset E) (e : E) :
    CanAug ends F1 F2 e ↔ CanAug ends F2 F1 e := Or.comm

private lemma unused_symm (F1 F2 : Finset E) (e : E) :
    Unused F1 F2 e ↔ Unused F2 F1 e := And.comm

private lemma stepPath_iff {R1 R2 : E → E → Prop} (hiff : ∀ x y, R1 x y ↔ R2 x y)
    {a b : E} {n : ℕ} (p : StepPath R1 a b n) : StepPath R2 a b n := by
  induction p with
  | single => exact .single
  | snoc _ step ih => exact .snoc ih ((hiff _ _).mp step)

private lemma transport_path (ends : E → Sym2 V) {F1 F2 : Finset E} {a f e : E} {k : ℕ}
    (hf1 : f ∈ F1) (he1 : e ∉ F1)
    (hre : Reach ends F1 (ep ends e).1 (ep ends e).2)
    (hnot_fe : ¬ Reach ends (F1.erase f) (ep ends e).1 (ep ends e).2)
    (hstep_fe : Step ends F1 F2 f e)
    (hno_short : ∀ m ≤ k, ∀ x, Unused F1 F2 x → ¬ StepPath (Step ends F1 F2) a x m)
    (he_un : Unused F1 F2 e)
    {z : E} {m : ℕ} (hm : m ≤ k) (q : StepPath (Step ends F1 F2) a z m) :
    StepPath (Step ends (insert e (F1.erase f)) F2) a z m := by
  induction q with
  | single => exact .single
  | @snoc g h m0 q0 hgh ih =>
    have q0' := ih (by omega)
    apply StepPath.snoc q0'
    rcases hgh with ⟨hg1, hh1, hrh, hnot_gh⟩ | h2
    · left
      have hgf : g ≠ f := by
        intro hEq
        subst hEq
        exact hno_short (m0 + 1) hm e he_un (.snoc q0 hstep_fe)
      have hhe : h ≠ e := by
        intro hEq
        exact hno_short (m0 + 1) hm h (hEq ▸ he_un) (.snoc q0 (Or.inl ⟨hg1, hh1, hrh, hnot_gh⟩))
      have hno_sc : Reach ends (F1.erase g) (ep ends e).1 (ep ends e).2 := by
        by_contra hnot_ge
        exact hno_short (m0 + 1) hm e he_un (.snoc q0 (Or.inl ⟨hg1, he1, hre, hnot_ge⟩))
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hg1⟩), ?_, ?_, ?_⟩
      · intro hh'
        rcases Finset.mem_insert.mp hh' with rfl | hh''
        · exact hhe rfl
        · exact hh1 (Finset.mem_of_mem_erase hh'')
      · exact (reach_swap_iff ends hf1 hre hnot_fe _ _).mpr hrh
      · exact not_reach_erase_swap ends hnot_gh hno_sc
    · exact Or.inr h2

private lemma no_aug_path (ends : E → Sym2 V) :
    ∀ n : ℕ, ∀ F1 F2 : Finset E, MaxPair ends F1 F2 →
      ∀ a b : E, CanAug ends F1 F2 a → Unused F1 F2 b →
        StepPath (Step ends F1 F2) a b n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F1 F2 hmax a e haug hun p
    cases p with
    | single =>
      rcases haug with ⟨ha1, hnot1⟩ | ⟨ha2, hnot2⟩
      · have hval : ValidPair ends (insert a F1) F2 := by
          refine ⟨Finset.disjoint_insert_left.mpr ⟨hun.2, hmax.1.1⟩,
            isForest_insert ends hmax.1.2.1 ha1 hnot1, hmax.1.2.2⟩
        have hle := hmax.2 (insert a F1) F2 hval
        rw [Finset.card_insert_of_notMem ha1] at hle
        omega
      · have hval : ValidPair ends F1 (insert a F2) := by
          refine ⟨Finset.disjoint_insert_right.mpr ⟨hun.1, hmax.1.1⟩,
            hmax.1.2.1, isForest_insert ends hmax.1.2.2 ha2 hnot2⟩
        have hle := hmax.2 F1 (insert a F2) hval
        rw [Finset.card_insert_of_notMem ha2] at hle
        omega
    | @snoc f _ k p0 hstep =>
      have hno_short : ∀ m ≤ k, ∀ x, Unused F1 F2 x → ¬ StepPath (Step ends F1 F2) a x m :=
        fun m hm x hx q => ih m (by omega) F1 F2 hmax a x haug hx q
      have hswap_left : ∀ (G1 G2 : Finset E), MaxPair ends G1 G2 →
          CanAug ends G1 G2 a → Unused G1 G2 e →
          (∀ m ≤ k, ∀ x, Unused G1 G2 x → ¬ StepPath (Step ends G1 G2) a x m) →
          StepPath (Step ends G1 G2) a f k →
          (f ∈ G1 ∧ e ∉ G1 ∧ Reach ends G1 (ep ends e).1 (ep ends e).2 ∧
            ¬ Reach ends (G1.erase f) (ep ends e).1 (ep ends e).2) →
          False := by
        intro G1 G2 hGmax hGaug hGun hGno q0 ⟨hf1, he1, hre, hnot_fe⟩
        let G1' := insert e (G1.erase f)
        have hdisj' : Disjoint G1' G2 := by
          rw [Finset.disjoint_insert_left]
          exact ⟨hGun.2, Disjoint.mono_left (Finset.erase_subset f G1) hGmax.1.1⟩
        have hF1' : IsForest ends G1' := isForest_swap ends hGmax.1.2.1 he1 hnot_fe
        have hcard' : G1'.card = G1.card := by
          rw [Finset.card_insert_of_notMem (fun h => he1 (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hf1]
          have hpos : 0 < G1.card := Finset.card_pos.mpr ⟨f, hf1⟩
          omega
        have hmax' : MaxPair ends G1' G2 := by
          refine ⟨⟨hdisj', hF1', hGmax.1.2.2⟩, fun H1 H2 hH => ?_⟩
          rw [hcard']
          exact hGmax.2 H1 H2 hH
        have hfun' : Unused G1' G2 f := by
          refine ⟨?_, Finset.disjoint_left.mp hGmax.1.1 hf1⟩
          intro hf'
          rcases Finset.mem_insert.mp hf' with rfl | hf''
          · exact he1 hf1
          · exact (Finset.mem_erase.mp hf'').1 rfl
        have haug' : CanAug ends G1' G2 a := by
          rcases hGaug with ⟨ha1, hnot1⟩ | ⟨ha2, hnot2⟩
          · left
            have hae : a ≠ e := fun h => hGno 0 (Nat.zero_le k) a (h ▸ hGun) .single
            refine ⟨?_, ?_⟩
            · intro ha'
              rcases Finset.mem_insert.mp ha' with rfl | ha''
              · exact hae rfl
              · exact ha1 (Finset.mem_of_mem_erase ha'')
            · intro hr
              exact hnot1 ((reach_swap_iff ends hf1 hre hnot_fe _ _).mp hr)
          · exact Or.inr ⟨ha2, hnot2⟩
        have q0' : StepPath (Step ends G1' G2) a f k :=
          transport_path ends hf1 he1 hre hnot_fe (Or.inl ⟨hf1, he1, hre, hnot_fe⟩)
            hGno hGun le_rfl q0
        exact ih k (by omega) G1' G2 hmax' a f haug' hfun' q0'
      rcases hstep with h1 | h2
      · exact hswap_left F1 F2 hmax haug hun hno_short p0 h1
      · exact hswap_left F2 F1 (maxPair_symm ends hmax)
          ((canAug_symm ends F1 F2 a).mp haug)
          ((unused_symm F1 F2 e).mp hun)
          (fun m hm x hx q => hno_short m hm x ((unused_symm F1 F2 x).mpr hx)
            (stepPath_iff (fun u v => (step_symm ends F1 F2 u v).symm) q))
          (stepPath_iff (step_symm ends F1 F2) p0) h2

lemma exists_two_spanning_trees [Fintype V] [Fintype E] (ends : E → Sym2 V)
    (C : Set V → Finset E)
    (hc : ∀ S e, e ∈ C S ↔ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v))
    (hv : 2 ≤ Fintype.card V)
    (hcut : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → 4 ≤ (C S).card) :
    ∃ F1 F2 : Finset E, Disjoint F1 F2 ∧
      (∀ x y : V, Reach ends F1 x y) ∧ (∀ x y : V, Reach ends F2 x y) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let pool : Finset (Finset E × Finset E) :=
    Finset.univ.filter fun p => ValidPair ends p.1 p.2
  have hne_pool : pool.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, isForest_empty ends, isForest_empty ends⟩⟩
  obtain ⟨⟨F1, F2⟩, hmem, hmax_img⟩ := Finset.exists_max_image pool (fun p => p.1.card + p.2.card) hne_pool
  have hval : ValidPair ends F1 F2 := (Finset.mem_filter.mp hmem).2
  have hmax : MaxPair ends F1 F2 :=
    ⟨hval, fun G1 G2 hG => hmax_img (G1, G2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)⟩
  have hboth : (comps ends F1).card = 1 ∧ (comps ends F2).card = 1 := by
    by_contra hnot
    have hc1 : 1 ≤ (comps ends F1).card := comps_card_pos ends F1
    have hc2 : 1 ≤ (comps ends F2).card := comps_card_pos ends F2
    have hsum_c : 3 ≤ (comps ends F1).card + (comps ends F2).card := by
      by_contra hlt
      apply hnot
      omega
    let B : Finset E := Finset.univ.filter fun x =>
      ∃ y, Unused F1 F2 y ∧ Relation.ReflTransGen (Step ends F1 F2) x y
    have hun_B : ∀ e, Unused F1 F2 e → e ∈ B := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, .refl⟩
    have hnot_aug_B : ∀ e ∈ B, ¬ CanAug ends F1 F2 e := by
      intro e he haug
      obtain ⟨y, hy, hrtg⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨n, p⟩ := stepPath_of_reflTransGen hrtg
      exact no_aug_path ends n F1 F2 hmax e y haug hy p
    have hreach_B1 : ∀ e ∈ B, Reach ends (F1 ∩ B) (ep ends e).1 (ep ends e).2 := by
      intro e heB
      by_cases he1 : e ∈ F1
      · exact reach_of_mem ends (Finset.mem_inter.mpr ⟨he1, heB⟩)
      · have hre1 : Reach ends F1 (ep ends e).1 (ep ends e).2 := by
          by_contra hnr
          exact hnot_aug_B e heB (Or.inl ⟨he1, hnr⟩)
        apply reach_of_bridges_mem ends Finset.inter_subset_left hval.2.1 hre1
        intro f hf1 hnotf
        refine Finset.mem_inter.mpr ⟨hf1, ?_⟩
        obtain ⟨y, hy, hrtg⟩ := (Finset.mem_filter.mp heB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy,
          Relation.ReflTransGen.head (Or.inl ⟨hf1, he1, hre1, hnotf⟩) hrtg⟩
    have hreach_B2 : ∀ e ∈ B, Reach ends (F2 ∩ B) (ep ends e).1 (ep ends e).2 := by
      intro e heB
      by_cases he2 : e ∈ F2
      · exact reach_of_mem ends (Finset.mem_inter.mpr ⟨he2, heB⟩)
      · have hre2 : Reach ends F2 (ep ends e).1 (ep ends e).2 := by
          by_contra hnr
          exact hnot_aug_B e heB (Or.inr ⟨he2, hnr⟩)
        apply reach_of_bridges_mem ends Finset.inter_subset_left hval.2.2 hre2
        intro f hf2 hnotf
        refine Finset.mem_inter.mpr ⟨hf2, ?_⟩
        obtain ⟨y, hy, hrtg⟩ := (Finset.mem_filter.mp heB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy,
          Relation.ReflTransGen.head (Or.inr ⟨hf2, he2, hre2, hnotf⟩) hrtg⟩
    have hreach_eq (x y : V) :
        Reach ends (F1 ∩ B) x y ↔ Reach ends (F2 ∩ B) x y := by
      constructor
      · exact reach_of_edges_reach ends (fun e he => hreach_B2 e (Finset.mem_inter.mp he).2)
      · exact reach_of_edges_reach ends (fun e he => hreach_B1 e (Finset.mem_inter.mp he).2)
    have hcomps_eq : comps ends (F1 ∩ B) = comps ends (F2 ∩ B) := by
      have hcomp_eq : comp ends (F1 ∩ B) = comp ends (F2 ∩ B) := by
        funext x; ext y; simp only [mem_comp_iff, hreach_eq]
      simp [comps, hcomp_eq]
    set P := comps ends (F1 ∩ B)
    set r := P.card
    have hr_pos : 0 < r := comps_card_pos ends (F1 ∩ B)
    have hc1_le_r : (comps ends F1).card ≤ r :=
      comps_card_mono ends (Finset.inter_subset_left : F1 ∩ B ⊆ F1)
    have hc2_le_r : (comps ends F2).card ≤ r := by
      have h := comps_card_mono ends (Finset.inter_subset_left : F2 ∩ B ⊆ F2)
      rwa [← hcomps_eq] at h
    have hr_ge : 2 ≤ r := by omega
    let Cross : Finset E := Finset.univ.filter fun e =>
      ¬ Reach ends (F1 ∩ B) (ep ends e).1 (ep ends e).2
    have hCross_sub : Cross ⊆ (F1 \ B) ∪ (F2 \ B) := by
      intro e he
      have hnr := (Finset.mem_filter.mp he).2
      have henotB : e ∉ B := fun heB => hnr (hreach_B1 e heB)
      by_cases he1 : e ∈ F1
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he1, henotB⟩)
      · by_cases he2 : e ∈ F2
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he2, henotB⟩)
        · exact (henotB (hun_B e ⟨he1, he2⟩)).elim
    have hF1_eq := card_add_comps_eq_card ends F1 hval.2.1
    have hF2_eq := card_add_comps_eq_card ends F2 hval.2.2
    have hF1B_eq : (F1 ∩ B).card + r = Fintype.card V :=
      card_add_comps_eq_card ends (F1 ∩ B)
        (isForest_subset ends Finset.inter_subset_left hval.2.1)
    have hF2B_eq : (F2 ∩ B).card + r = Fintype.card V := by
      have h := card_add_comps_eq_card ends (F2 ∩ B)
        (isForest_subset ends Finset.inter_subset_left hval.2.2)
      rwa [← hcomps_eq] at h
    have hF1_split : (F1 \ B).card + (F1 ∩ B).card = F1.card := Finset.card_sdiff_add_card_inter F1 B
    have hF2_split : (F2 \ B).card + (F2 ∩ B).card = F2.card := Finset.card_sdiff_add_card_inter F2 B
    have hCross_le : Cross.card ≤ 2 * r - 3 := by
      have h1 := (Finset.card_le_card hCross_sub).trans (Finset.card_union_le _ _)
      omega
    have hC_ge (D : Finset V) (hD : D ∈ P) : 4 ≤ (C (D : Set V)).card := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
      have hne1 : (comp ends (F1 ∩ B) x : Set V).Nonempty :=
        ⟨x, mem_comp_self ends (F1 ∩ B) x⟩
      have hne2 : (comp ends (F1 ∩ B) x : Set V)ᶜ.Nonempty := by
        obtain ⟨D', hD'P, hD'ne⟩ := Finset.exists_mem_ne (show 1 < P.card by omega) (comp ends (F1 ∩ B) x)
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hD'P
        refine ⟨y, ?_⟩
        intro hy
        exact hD'ne (comp_eq_of_reach ends (F1 ∩ B)
          (reach_symm ends (F1 ∩ B) ((mem_comp_iff ends (F1 ∩ B) x y).mp hy)))
      exact hcut (comp ends (F1 ∩ B) x : Set V) hne1 hne2
    have hsum_lo : 4 * r ≤ ∑ D ∈ P, (C (D : Set V)).card := by
      calc 4 * r = ∑ _D ∈ P, 4 := by simp [r, mul_comm]
        _ ≤ ∑ D ∈ P, (C (D : Set V)).card := Finset.sum_le_sum hC_ge
    have hC_sub_Cross (D : Finset V) (hD : D ∈ P) : C (D : Set V) ⊆ Cross := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
      intro e he
      obtain ⟨u, hu, v, hv, heq⟩ := (hc (comp ends (F1 ∩ B) x : Set V) e).mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hre
      have hpair : (u = (ep ends e).1 ∧ v = (ep ends e).2) ∨
          (u = (ep ends e).2 ∧ v = (ep ends e).1) := by
        have := (ep_eq ends e).trans heq
        exact (Sym2.eq_iff.mp this).imp (fun h => ⟨h.1.symm, h.2.symm⟩)
          (fun h => ⟨h.2.symm, h.1.symm⟩)
      have huv : Reach ends (F1 ∩ B) u v := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hre
        · exact reach_symm ends _ hre
      have hxu : Reach ends (F1 ∩ B) x u := (mem_comp_iff ends (F1 ∩ B) x u).mp hu
      exact hv ((mem_comp_iff ends (F1 ∩ B) x v).mpr (reach_trans ends _ hxu huv))
    have hsum_hi : ∑ D ∈ P, (C (D : Set V)).card ≤ 2 * Cross.card := by
      have hrewrite : ∑ D ∈ P, (C (D : Set V)).card =
          ∑ e ∈ Cross, (P.filter fun (D : Finset V) => e ∈ C (D : Set V)).card := by
        calc ∑ D ∈ P, (C (D : Set V)).card
            = ∑ D ∈ P, ∑ e ∈ Cross, if e ∈ C (D : Set V) then 1 else 0 := by
              refine Finset.sum_congr rfl fun D hD => ?_
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hC_sub_Cross D hD)]
              simp
          _ = ∑ e ∈ Cross, ∑ D ∈ P, if e ∈ C (D : Set V) then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ Cross, (P.filter fun (D : Finset V) => e ∈ C (D : Set V)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_boole]
              simp
      rw [hrewrite]
      calc ∑ e ∈ Cross, (P.filter fun (D : Finset V) => e ∈ C (D : Set V)).card
          ≤ ∑ _e ∈ Cross, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hsub2 : (P.filter fun (D : Finset V) => e ∈ C (D : Set V)) ⊆
                ({comp ends (F1 ∩ B) (ep ends e).1, comp ends (F1 ∩ B) (ep ends e).2} : Finset (Finset V)) := by
              intro D hD
              obtain ⟨hDP, heD⟩ := Finset.mem_filter.mp hD
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hDP
              obtain ⟨u, hu, _, _, heq⟩ := (hc (comp ends (F1 ∩ B) x : Set V) e).mp heD
              have hpair : u = (ep ends e).1 ∨ u = (ep ends e).2 := by
                have := (ep_eq ends e).trans heq
                rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl h1.symm
                · exact Or.inr h2.symm
              have hxu : Reach ends (F1 ∩ B) x u := (mem_comp_iff ends (F1 ∩ B) x u).mp hu
              rw [comp_eq_of_reach ends (F1 ∩ B) hxu]
              rcases hpair with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            refine (Finset.card_le_card hsub2).trans Finset.card_le_two
        _ = 2 * Cross.card := by simp [mul_comm]
    omega
  refine ⟨F1, F2, hval.1, ?_, ?_⟩
  · intro x y
    have heq : comp ends F1 x = comp ends F1 y := by
      have h1 : comp ends F1 x ∈ comps ends F1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : comp ends F1 y ∈ comps ends F1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.card_le_one.mp (le_of_eq hboth.1) (comp ends F1 x) h1 (comp ends F1 y) h2
    exact (comp_eq_iff ends F1 x y).mp heq
  · intro x y
    have heq : comp ends F2 x = comp ends F2 y := by
      have h1 : comp ends F2 x ∈ comps ends F2 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : comp ends F2 y ∈ comps ends F2 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.card_le_one.mp (le_of_eq hboth.2) (comp ends F2 x) h1 (comp ends F2 y) h2
    exact (comp_eq_iff ends F2 x y).mp heq

end Graph

end OpgPartEdgeConnR3H1R1H1

theorem OMA.solution : OMA.R_opg_partitioning_edge_connectivity_R3_H1_R1.H1 := by
  intro V E _ _ ends hv _ hconn
  let C : Set V → Finset E := fun S => Finset.univ.filter fun e =>
    ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)
  have hc (S : Set V) (e : E) : e ∈ C S ↔ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v) := by
    simp [C]
  have hcut : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → 4 ≤ (C S).card := by
    have h := (bounds ends 4 Finset.univ C hc).mp (by simpa using hconn)
    intro S hs ht
    simpa using h S hs ht
  obtain ⟨F1, F2, hdisj, h1, h2⟩ :=
    OpgPartEdgeConnR3H1R1H1.exists_two_spanning_trees ends C hc hv hcut
  refine ⟨F1, fun S ⟨x, hx⟩ ⟨y, hy⟩ _ => ?_⟩
  have hcross : ∀ F : Finset E, (∀ u v : V, OpgPartEdgeConnR3H1R1H1.Reach ends F u v) →
      ∃ e ∈ F, e ∈ C S := by
    intro F hF
    have hxy := hF x y
    clear hF
    revert hy
    induction hxy with
    | refl => intro hy; exact (hy hx).elim
    | @tail u v _ step ih =>
      intro hv'
      by_cases hu : u ∈ S
      · obtain ⟨e, heF, heq⟩ := step
        exact ⟨e, heF, (hc S e).mpr ⟨u, hu, v, hv', heq⟩⟩
      · exact ih hu
  constructor
  · obtain ⟨e, he1, heC⟩ := hcross F1 h1
    exact Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he1, heC⟩⟩
  · obtain ⟨e, he2, heC⟩ := hcross F2 h2
    refine Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨?_, heC⟩⟩
    exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj he2)
