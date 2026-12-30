import OMAReductions.R_Erdos600_erdos_600_parts_i_R3
import Mathlib

/-
Copyright 2026 Qwert-ly
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/
-- Credit: @Qwert-ly

/-! A finite transversal for common-neighbor supports in Erdős problem 600. -/

namespace E600Packing

open Finset SimpleGraph
open scoped Classical

-- A maximal family avoiding a symmetric conflict relation also dominates the ground set.
lemma pack {α : Type} (A : Finset α) (R : α → α → Prop)
    (sym : ∀ x y, R x y → R y x) :
    ∃ P : Finset α, P ⊆ A ∧
      (∀ x ∈ P, ∀ y ∈ P, R x y → x = y) ∧
      ∀ x ∈ A, ∃ y ∈ P, x = y ∨ R x y := by
  let good (P : Finset α) := ∀ x ∈ P, ∀ y ∈ P, R x y → x = y
  let B := A.powerset.filter good
  have hb : ∅ ∈ B := by simp [B, good]
  obtain ⟨P, hP, hmax⟩ := exists_max_image B card ⟨_, hb⟩
  obtain ⟨hsub, hp⟩ := mem_filter.mp hP
  have hs := mem_powerset.mp hsub
  refine ⟨P, hs, hp, ?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ P := fun he => (h x he).1 rfl
  have hi : insert x P ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hb with rfl | hb₁
    · rfl
    · exact ((h _ hb₁).2 hab).elim
    · exact ((h _ ha₁).2 (sym _ _ hab)).elim
    · exact hp _ ha₁ _ hb₁ hab
  have := hmax _ hi
  rw [card_insert_of_notMem hn] at this
  omega

lemma unionBound {α β : Type} [DecidableEq β] (P : Finset α) (f : α → Finset β) (k : ℕ)
    (h : ∀ x ∈ P, (f x).card ≤ k) :
    (P.biUnion f).card ≤ P.card * k := by
  calc
    _ ≤ ∑ x ∈ P, (f x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ P, k := sum_le_sum h
    _ = _ := by simp

variable {n r m : ℕ} (G : SimpleGraph (Fin n))

noncomputable def W (x y : Fin n) :=
  univ.filter fun z => G.Adj x z ∧ G.Adj y z

lemma memW {x y z : Fin n} : z ∈ W G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [W]

lemma triMem {α : Type} [Fintype α] (H : SimpleGraph α) (x y : α) (t : Finset α) :
    t ∈ H.trianglesContaining s(x,y) ↔ H.IsNClique 3 t ∧ x ∈ t ∧ y ∈ t := by
  simp only [trianglesContaining, mem_filter, mem_cliqueFinset_iff, Sym2.toFinset_mk_eq,
    insert_subset_iff, singleton_subset_iff]

lemma triangles {x y : Fin n} (h : G.Adj x y) :
    (G.trianglesContaining s(x,y)).card = (W G x y).card := by
  let f (z : Fin n) : Finset (Fin n) := {x,y,z}
  have eq : G.trianglesContaining s(x,y) = (W G x y).image f := by
    ext t
    rw [triMem, mem_image]
    constructor
    · rintro ⟨ht, hs⟩
      have hlt : ({x,y} : Finset _).card < t.card := by
        rw [ht.card_eq]
        exact lt_of_le_of_lt (card_insert_le _ _) (by simp)
      obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hf : f z = t := by
        have hsub : insert z ({x,y} : Finset _) ⊆ t := insert_subset hz (insert_subset hs.1 (singleton_subset_iff.mpr hs.2))
        have he := eq_of_subset_of_card_le hsub (by
          rw [ht.card_eq, card_insert_of_notMem hz', card_pair h.ne])
        rw [insert_comm z x, show ({z,y} : Finset _) = {y,z} from pair_comm _ _] at he
        exact he
      rw [← hf] at ht
      exact ⟨z, (memW G).mpr (is3Clique_triple_iff.mp ht).2, hf⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨is3Clique_triple_iff.mpr ⟨h, (memW G).mp hz⟩, by simp [f]⟩
  rw [eq]
  apply card_image_of_injOn
  intro z hz w _ he
  have ha := (memW G).mp hz
  have hm : z ∈ f w := he ▸ (show z ∈ f z by simp [f])
  simpa [f, ha.1.ne.symm, ha.2.ne.symm] using hm

lemma threshold (n k : ℕ) :
    Erdos600.Erdos600Prop n (Erdos600.eFunction n k) k := by
  apply Nat.sInf_mem (s := {e | Erdos600.Erdos600Prop n e k})
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, ?_⟩
  intro H hh
  exact absurd (card_le_univ H.edgeFinset) (Nat.not_le.mpr hh)

noncomputable def common : Sym2 (Fin n) → Finset (Fin n) :=
  Sym2.lift ⟨W G, fun x y => by ext z; simp only [memW, and_comm]⟩

def eligible (r : ℕ) (e : Sym2 (Fin n)) : Prop :=
  ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ 1 ≤ (common G e).card ∧ (common G e).card ≤ r

lemma elig {x y : Fin n} :
    eligible G r s(x,y) ↔ x ≠ y ∧ ¬ G.Adj x y ∧
      1 ≤ (W G x y).card ∧ (W G x y).card ≤ r := by
  rfl

-- Both orientations are recorded so that a conflict is literally a shared pair.
noncomputable def supp (e : Sym2 (Fin n)) :=
  (e.toFinset ×ˢ common G e) ∪ (common G e ×ˢ e.toFinset)

lemma inSupp {e : Sym2 (Fin n)} {a b : Fin n} :
    (a,b) ∈ supp G e ↔ (a ∈ e ∧ b ∈ common G e) ∨ (a ∈ common G e ∧ b ∈ e) := by
  simp [supp, Sym2.mem_toFinset]

lemma flipSupp {e : Sym2 (Fin n)} {a b : Fin n} (h : (a,b) ∈ supp G e) :
    (b,a) ∈ supp G e := by
  rw [inSupp] at h ⊢
  tauto

lemma suppBound {e : Sym2 (Fin n)} (h : eligible G r e) : (supp G e).card ≤ 4*r := by
  have hc : e.toFinset.card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.toFinset_mk_eq]
      exact (card_insert_le _ _).trans (by simp)
  apply (card_union_le _ _).trans
  rw [card_product, card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul hc h.2.2.2)
    (Nat.mul_le_mul h.2.2.2 hc)).trans (by omega)

abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def Packed (r : ℕ) (P : Edges n) : Prop :=
  (∀ e ∈ P, eligible G r e) ∧
  ∀ e ∈ P, ∀ f ∈ P, (∃ p ∈ supp G e, p ∈ supp G f) → e = f

noncomputable def aug (F : Edges n) := G ⊔ fromEdgeSet (F : Set (Sym2 (Fin n)))

variable {G} {F P : Edges n}

lemma Packed.sub (hp : Packed G r P) (hs : F ⊆ P) : Packed G r F :=
  ⟨fun e he => hp.1 e (hs he), fun e he f hf => hp.2 e (hs he) f (hs hf)⟩

lemma Packed.info (hp : Packed G r F) {x y : Fin n} (h : s(x,y) ∈ F) :
    x ≠ y ∧ ¬ G.Adj x y ∧ 1 ≤ (W G x y).card ∧ (W G x y).card ≤ r :=
  (elig G).mp (hp.1 _ h)

lemma Packed.adj (hp : Packed G r F) {x y : Fin n} :
    (aug G F).Adj x y ↔ G.Adj x y ∨ s(x,y) ∈ F := by
  rw [aug, sup_adj, fromEdgeSet_adj, mem_coe]
  exact or_congr_right ⟨And.left, fun h => ⟨h, (hp.info h).1⟩⟩

lemma Packed.count (hp : Packed G r F) :
    (aug G F).edgeFinset.card = G.edgeFinset.card + F.card := by
  have he : (aug G F).edgeFinset = G.edgeFinset ∪ F := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_union, mem_edgeFinset, mem_edgeFinset]
      exact hp.adj
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun e he hf => (hp.1 e hf).2.1 (mem_edgeFinset.mp he)

def Sparse (G : SimpleGraph (Fin n)) (F : Edges n) : Prop :=
  ∀ x y z : Fin n, s(x,y) ∈ F → s(x,z) ∈ F → ¬ (aug G F).Adj y z

lemma newCommon (hp : Packed G r F) (hs : Sparse G F)
    {x y : Fin n} (h : s(x,y) ∈ F) : W (aug G F) x y = W G x y := by
  ext z
  rw [memW, memW]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(hp.adj.mp hx).resolve_right (fun hz => hs x y z h hz hy),
      (hp.adj.mp hy).resolve_right (fun hz => hs y x z (by rwa [Sym2.eq_swap]) hz hx)⟩
  · exact fun ⟨hx, hy⟩ => ⟨hp.adj.mpr (.inl hx), hp.adj.mpr (.inl hy)⟩

-- A newly acquired common neighbor determines a packed edge using the old edge.
lemma witness (hp : Packed G r F) (hs : Sparse G F)
    {x y z : Fin n} (h : G.Adj x y) (hz : z ∈ W (aug G F) x y \ W G x y) :
    ∃ a, (a = x ∨ a = y) ∧ s(a,z) ∈ F ∧ (x,y) ∈ supp G s(a,z) := by
  obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
  obtain ⟨hx, hy⟩ := (memW _).mp hz
  have hold := hp.adj.mpr (Or.inl h)
  rcases hp.adj.mp hx with hx' | hx'
  · have hf := (hp.adj.mp hy).resolve_left (fun hy' => hn ((memW G).mpr ⟨hx', hy'⟩))
    have hw : x ∈ W G y z := by
      rw [← newCommon hp hs hf]
      exact (memW _).mpr ⟨hold.symm, hx.symm⟩
    exact ⟨y, .inr rfl, hf, (inSupp G).mpr (.inr ⟨hw, Sym2.mem_mk_left _ _⟩)⟩
  · have hw : y ∈ W G x z := by
      rw [← newCommon hp hs hx']
      exact (memW _).mpr ⟨hold, hy.symm⟩
    exact ⟨x, .inl rfl, hx', (inSupp G).mpr (.inl ⟨Sym2.mem_mk_left _ _, hw⟩)⟩

lemma oldBound (hp : Packed G r F) (hs : Sparse G F)
    {x y : Fin n} (h : G.Adj x y) :
    (W (aug G F) x y).card ≤ (W G x y).card + 1 := by
  have hsmall : (W (aug G F) x y \ W G x y).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨a, ha, he, hp₁⟩ := witness hp hs h hz
    obtain ⟨b, _, hf, hp₂⟩ := witness hp hs h hw
    rcases Sym2.eq_iff.mp (hp.2 _ he _ hf ⟨_, hp₁, hp₂⟩) with hh | hh
    · exact hh.2
    have hw' := (memW _).mp (mem_sdiff.mp hw).1
    rcases ha with rfl | rfl
    · exact (hw'.1.ne hh.1).elim
    · exact (hw'.2.ne hh.1).elim
  exact (card_le_card_sdiff_add_card (t := W G x y)).trans (by omega)

def Loaded (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ x y, G.Adj x y → 1 ≤ (W G x y).card ∧ (W G x y).card < r

lemma augmentedLoad (hl : Loaded G r) (hp : Packed G r F) (hs : Sparse G F)
    {e : Sym2 (Fin n)} (he : e ∈ (aug G F).edgeFinset) :
    1 ≤ ((aug G F).trianglesContaining e).card ∧
      ((aug G F).trianglesContaining e).card ≤ r := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h : (aug G F).Adj x y := mem_edgeFinset.mp he
    rw [triangles _ h]
    rcases hp.adj.mp h with ho | hn
    · have hsub : W G x y ⊆ W (aug G F) x y := by
        intro z hz
        obtain ⟨hx, hy⟩ := (memW G).mp hz
        exact (memW _).mpr ⟨hp.adj.mpr (.inl hx), hp.adj.mpr (.inl hy)⟩
      exact ⟨(hl _ _ ho).1.trans (card_le_card hsub),
        (oldBound hp hs ho).trans (hl _ _ ho).2⟩
    · rw [newCommon hp hs hn]
      exact (hp.info hn).2.2

lemma forbidden (hl : Loaded G r)
    (ht : Erdos600.eFunction n (r + 1) ≤ G.edgeFinset.card + m)
    (hp : Packed G r F) (hs : Sparse G F) : F.card < m := by
  by_contra! h
  have hsize : (aug G F).edgeFinset.card ≥ Erdos600.eFunction n (r + 1) := by
    rw [hp.count]
    exact ht.trans (Nat.add_le_add_left h _)
  obtain ⟨e, he, hbig⟩ := threshold n (r+1) (aug G F) hsize
    (fun _ he => card_pos.mp (augmentedLoad hl hp hs he).1)
  exact Nat.not_succ_le_self _ (hbig.trans (augmentedLoad hl hp hs he).2)

def Indep (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, G.Adj x y → x = y

noncomputable def leaves (P : Edges n) (v : Fin n) :=
  univ.filter fun x => s(v,x) ∈ P

lemma leaf {v x : Fin n} : x ∈ leaves P v ↔ s(v,x) ∈ P := by
  simp [leaves]

lemma star (hl : Loaded G r)
    (ht : Erdos600.eFunction n (r + 1) ≤ G.edgeFinset.card + m)
    (hp : Packed G r P) (v : Fin n) {I : Finset (Fin n)}
    (hi : I ⊆ leaves P v) (hind : Indep G I) : I.card < m := by
  let F := I.image fun x => s(v,x)
  have hf : F ⊆ P := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    exact leaf.mp (hi hx)
  have hc : F.card = I.card := by
    apply card_image_of_injOn
    intro x _ y _ he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    · exact h.2.trans h.1
  have shape {a b : Fin n} (he : s(a,b) ∈ F) :
      (a = v ∧ b ∈ I) ∨ (b = v ∧ a ∈ I) := by
    obtain ⟨w, hw, he⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, hw⟩
    · exact .inr ⟨rfl, hw⟩
  rw [← hc]
  refine forbidden hl ht (hp.sub hf) ?_
  intro x y z hxy hxz hyz
  have hne := (hp.info (hf hxy)).1
  have hne' := (hp.info (hf hxz)).1
  have hv : x = v := by
    by_contra h
    exact hyz.ne (((shape hxy).resolve_left (fun a => h a.1)).1.trans
      ((shape hxz).resolve_left (fun a => h a.1)).1.symm)
  subst x
  rcases (hp.sub hf).adj.mp hyz with ho | hn
  · have hy := ((shape hxy).resolve_right (fun a => hne a.1.symm)).2
    have hz := ((shape hxz).resolve_right (fun a => hne' a.1.symm)).2
    exact hyz.ne (hind y hy z hz ho)
  · exact (shape hn).elim (fun a => hne a.1.symm) (fun a => hne' a.1.symm)

noncomputable def nbrs (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (x : Fin n) :=
  L.filter (G.Adj x)

lemma small {k : ℕ} (hk : 0 < k) (L : Finset (Fin n))
    (hdeg : ∀ x ∈ L, (nbrs G L x).card < k)
    (hi : ∀ I ⊆ L, Indep G I → I.card < m) : L.card < m * k := by
  obtain ⟨I, hs, hind, hdom⟩ := pack L G.Adj (fun _ _ h => h.symm)
  let B (x : Fin n) := insert x (nbrs G L x)
  have hcov : L ⊆ I.biUnion B := by
    intro x hx
    obtain ⟨y, hy, h⟩ := hdom x hx
    refine mem_biUnion.mpr ⟨y, hy, mem_insert.mpr ?_⟩
    exact h.imp_right fun hxy => mem_filter.mpr ⟨hx, hxy.symm⟩
  have hb : ∀ x ∈ I, (B x).card ≤ k :=
    fun x hx => (card_insert_le _ _).trans (hdeg x (hs hx))
  exact lt_of_le_of_lt ((card_le_card hcov).trans (unionBound I B k hb))
    (Nat.mul_lt_mul_of_pos_right (hi I hs hind) hk)

lemma degreeBound (hr : 2 ≤ r) (hm : 1 ≤ m) (hl : Loaded G r)
    (ht : Erdos600.eFunction n (r + 1) ≤ G.edgeFinset.card + m)
    (hp : Packed G r P) (v : Fin n) : (leaves P v).card ≤ r * m^2 := by
  let L := leaves P v
  have hi : ∀ I ⊆ L, Indep G I → I.card < m := fun _ => star hl ht hp v
  have hdeg : ∀ x ∈ L, (nbrs G L x).card < m * r := by
    intro x _
    refine small (by omega : 0 < r) _ ?_ (fun I hs => hi I (hs.trans (filter_subset _ _)))
    intro y hy
    have hxy := (mem_filter.mp hy).2
    have hsub : nbrs G (nbrs G L x) y ⊆ W G x y := by
      intro z hz
      obtain ⟨hz, hyz⟩ := mem_filter.mp hz
      exact (memW G).mpr ⟨(mem_filter.mp hz).2, hyz⟩
    exact lt_of_le_of_lt (card_le_card hsub) (hl x y hxy).2
  exact (small (by positivity : 0 < m * r) L hdeg hi).le.trans (by ring_nf; exact le_rfl)

-- The endpoints of a maximal matching cover every packed edge.
lemma packingBound (hr : 2 ≤ r) (hm : 1 ≤ m) (hl : Loaded G r)
    (ht : Erdos600.eFunction n (r + 1) ≤ G.edgeFinset.card + m)
    (hp : Packed G r P) : P.card ≤ 2 * r * m^3 := by
  obtain ⟨M, hsub, hmatch, hdom⟩ := pack P (fun e f => ∃ x, x ∈ e ∧ x ∈ f)
    (fun _ _ ⟨x, h, h'⟩ => ⟨x, h', h⟩)
  have hm' : M.card < m := by
    refine forbidden hl ht (hp.sub hsub) ?_
    intro x y z he hf h
    have heq := hmatch _ he _ hf ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    rcases Sym2.eq_iff.mp heq with h' | h'
    · exact h.ne h'.2
    · exact h.ne (h'.2.trans h'.1)
  let C := M.biUnion Sym2.toFinset
  have hc : C.card ≤ m * 2 := by
    refine (unionBound M Sym2.toFinset 2 ?_).trans (Nat.mul_le_mul_right _ hm'.le)
    intro e _
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.toFinset_mk_eq]
      exact (card_insert_le _ _).trans (by simp)
  let B (v : Fin n) := (leaves P v).image fun x => s(v,x)
  have hcov : P ⊆ C.biUnion B := by
    intro e he
    obtain ⟨f, hf, h⟩ := hdom e he
    have hx : ∃ x, x ∈ e ∧ x ∈ f := by
      rcases h with rfl | h
      · exact ⟨_, Sym2.out_fst_mem _, Sym2.out_fst_mem _⟩
      · exact h
    obtain ⟨x, hxe, hxf⟩ := hx
    have hxc : x ∈ C := mem_biUnion.mpr ⟨f, hf, Sym2.mem_toFinset.mpr hxf⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact mem_biUnion.mpr ⟨x, hxc, mem_image.mpr ⟨y, leaf.mpr he, rfl⟩⟩
  calc
    _ ≤ (C.biUnion B).card := card_le_card hcov
    _ ≤ C.card * (r * m^2) := unionBound C B _ fun v _ =>
      card_image_le.trans (degreeBound hr hm hl ht hp v)
    _ ≤ m * 2 * (r * m^2) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

lemma solve (hr : 2 ≤ r) (hm : 1 ≤ m) (hl : Loaded G r)
    (ht : Erdos600.eFunction n (r + 1) ≤ G.edgeFinset.card + m) :
    ∃ D : Finset (Fin n × Fin n), D.card ≤ 8 * r^2 * m^3 ∧
      ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y →
        1 ≤ (W G x y).card → (W G x y).card ≤ r →
          ∃ z ∈ W G x y, (x,z) ∈ D ∨ (y,z) ∈ D := by
  let A := univ.filter (eligible G r)
  obtain ⟨P, hsub, hd, hdom⟩ := pack A (fun e f => ∃ p ∈ supp G e, p ∈ supp G f)
    (fun _ _ ⟨p, h, h'⟩ => ⟨p, h', h⟩)
  have hp : Packed G r P := ⟨fun _ he => (mem_filter.mp (hsub he)).2, hd⟩
  refine ⟨P.biUnion (supp G), ?_, ?_⟩
  · calc
      _ ≤ P.card * (4*r) := unionBound P _ _ fun e he => suppBound G (hp.1 e he)
      _ ≤ 2 * r * m^3 * (4*r) := Nat.mul_le_mul_right _ (packingBound hr hm hl ht hp)
      _ = 8 * r^2 * m^3 := by ring
  intro x y hxy hn hlo hhi
  have he : s(x,y) ∈ A :=
    mem_filter.mpr ⟨mem_univ _, (elig G).mpr ⟨hxy, hn, hlo, hhi⟩⟩
  obtain ⟨f, hf, h⟩ := hdom _ he
  have hit (a z : Fin n) (ha : a ∈ s(x,y)) (hz : z ∈ W G x y)
      (hpz : (a,z) ∈ supp G f) :
      ∃ w ∈ W G x y, (x,w) ∈ P.biUnion (supp G) ∨ (y,w) ∈ P.biUnion (supp G) := by
    have hw : (a,z) ∈ P.biUnion (supp G) := mem_biUnion.mpr ⟨f, hf, hpz⟩
    refine ⟨z, hz, ?_⟩
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact .inl hw
    · exact .inr hw
  rcases h with heq | ⟨⟨a,b⟩, hab, hf'⟩
  · obtain ⟨z, hz⟩ := card_pos.mp hlo
    apply hit x z (Sym2.mem_mk_left _ _) hz
    rw [← heq]
    exact (inSupp G).mpr (.inl ⟨Sym2.mem_mk_left _ _, hz⟩)
  · rcases (inSupp G).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hit a b ha hb hf'
    · exact hit b a hb ha (flipSupp G hf')

end E600Packing

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_i_R3.H2 := by
  intro r m n hr hm G hl ht
  exact E600Packing.solve hr hm (G := G) hl ht
