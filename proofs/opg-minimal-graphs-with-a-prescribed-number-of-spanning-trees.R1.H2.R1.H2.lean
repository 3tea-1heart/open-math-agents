import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1
import Mathlib

-- Projection of the merged proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2
-- (Cayley's formula; proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2.lean on main,
-- by Samuel Kahessay), restricted to k ≠ 3 for the split reduction by @thread3d (PR #300987).

/-!
Cayley's formula for the complete graph on `Fin k`.

Proof: a spanning tree is encoded by its parent map towards the root (each non-root vertex points
to a neighbour strictly closer to the root). Parent maps are counted through rooted forest maps
(non-root vertices `U` pointing into `U ∪ R`, with a strictly decreasing rank), using the
first-layer recursion `F(U, R) = ∑_{A ⊆ U} |R| ^ |A| F(U - A, A)` and the binomial theorem,
giving `F(U, R) = |R| (|U| + |R|) ^ (|U| - 1)`.
-/

namespace OMA.CayleyH2Aux

open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
noncomputable def Fo (U R : Finset α) : Finset (α → α) :=
  {f | (∀ x ∉ U, f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧ ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x}

theorem mem_Fo {U R : Finset α} {f : α → α} : f ∈ Fo U R ↔
    (∀ x ∉ U, f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧ ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x := by
  simp [Fo]

theorem card_rec {U R : Finset α} (hUR : Disjoint U R) :
    #(Fo U R) = ∑ A ∈ U.powerset, #(Fo (U \ A) A) * #R ^ #A := by
  rw [card_eq_sum_card_fiberwise (f := fun f => {x ∈ U | f x ∈ R}) (t := U.powerset)
    fun _ _ => mem_powerset.2 (filter_subset _ _)]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  have hd := disjoint_left.1 hUR
  rw [← show #(Fintype.piFinset fun x => if x ∈ A then R else {x}) = #R ^ #A by
    simp [apply_ite card], ← card_product]
  refine card_nbij' (fun f => (A.piecewise id f, A.piecewise f id)) (fun p => A.piecewise p.2 p.1)
    (fun f hf => ?_) (fun p hp => ?_) (fun f _ => ?_) (fun p hp => ?_)
  · obtain ⟨hg, rfl⟩ := mem_filter.1 hf
    obtain ⟨h1, h2, ρ, h3⟩ := mem_Fo.1 hg
    refine mem_product.2 ⟨mem_Fo.2 ⟨?_, ?_, ρ, ?_⟩, Fintype.mem_piFinset.2 ?_⟩ <;> intro x <;>
      grind [Finset.piecewise]
  · obtain ⟨hg, hh⟩ := mem_product.1 hp
    obtain ⟨g1, g2, ρ, g3⟩ := mem_Fo.1 hg
    rw [Fintype.mem_piFinset] at hh
    refine mem_filter.2 ⟨mem_Fo.2 ⟨?_, ?_, fun x => if x ∈ U then ρ x + 1 else 0, ?_⟩, ext ?_⟩ <;>
      intro x <;> grind [Finset.piecewise]
  · ext x
    grind [Finset.piecewise]
  · obtain ⟨hg, hh⟩ := mem_product.1 hp
    rw [mem_Fo] at hg
    rw [Fintype.mem_piFinset] at hh
    refine Prod.ext ?_ ?_ <;> ext x <;> grind [Finset.piecewise]

def Tc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, k => k * (m + 1 + k) ^ m

theorem card_Fo (m : ℕ) : ∀ U R : Finset α, #U = m → Disjoint U R → #(Fo U R) = Tc m #R := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U R hm hUR
    obtain _ | n := m
    · rw [card_eq_zero.1 hm, Tc]
      exact card_eq_one.2 ⟨id, by ext; simp [mem_Fo, funext_iff]⟩
    have key : ∀ A ∈ U.powerset, #(Fo (U \ A) A) * #R ^ #A = Tc (n + 1 - #A) #A * #R ^ #A := by
      intro A hA
      rw [mem_powerset] at hA
      congr 1
      obtain rfl | h := A.eq_empty_or_nonempty
      · simp only [Tc, sdiff_empty, card_empty, Nat.sub_zero, zero_mul]
        refine card_eq_zero.2 (eq_empty_of_forall_notMem fun f hf => ?_)
        obtain ⟨-, h, ρ, hρ⟩ := mem_Fo.1 hf
        obtain ⟨x, hx, hmin⟩ := exists_min_image U ρ (card_pos.1 (by omega))
        exact (hmin _ (by simpa using h x hx)).not_gt (hρ x hx)
      · exact ih _ (by have := h.card_pos; omega) _ _ (hm ▸ card_sdiff_of_subset hA) sdiff_disjoint
    rw [card_rec hUR, sum_congr rfl key, sum_powerset_apply_card (fun j => Tc (n + 1 - j) j * #R ^ j),
      hm, sum_range_succ', show Tc (n + 1) #R = #R * (#R + (n + 1)) ^ n by rw [Tc, add_comm #R],
      add_pow, mul_sum, show Tc (n + 1 - 0) 0 = 0 by simp [Tc], zero_mul, smul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hj)
    simp only [smul_eq_mul, Nat.add_sub_add_right, Nat.add_sub_cancel_left, Nat.cast_id]
    obtain _ | d := d
    · simp [Tc, pow_succ']
    rw [Tc]
    linear_combination (d + 1 + (j + 1)) ^ d * #R ^ (j + 1) *
      (Nat.add_one_mul_choose_eq (j + (d + 1)) j).symm

def Phi (r : α) (f : α → α) : Set (Sym2 α) := (fun x => s(x, f x)) '' {r}ᶜ

theorem mem_tree {r : α} {f : α → α} (hf : f ∈ Fo {r}ᶜ {r}) :
    f r = r ∧ ∃ ρ : α → ℕ, ∀ x ≠ r, ρ (f x) < ρ x := by
  simpa using (mem_Fo.1 hf).imp_right And.right

theorem ncard_Phi {r : α} {f : α → α} {ρ : α → ℕ} (hρ : ∀ x ≠ r, ρ (f x) < ρ x) :
    (Phi r f).ncard = Fintype.card α - 1 := by
  rw [Phi, Set.InjOn.ncard_image, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  intro x hx y hy h
  obtain ⟨h1, -⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h
  · exact h1
  have := hρ x hx
  have := hρ y hy
  grind

theorem Phi_tree {r : α} {f : α → α} {ρ : α → ℕ} (hρ : ∀ x ≠ r, ρ (f x) < ρ x) :
    Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet ∧ (fromEdgeSet (Phi r f)).IsTree := by
  have hne (x) (hx : x ≠ r) : x ≠ f x := fun h => (hρ x hx).ne (congrArg ρ h).symm
  have hs : Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet := by
    rintro _ ⟨x, hx, rfl⟩
    exact hne x hx
  have hr (x) : (fromEdgeSet (Phi r f)).Reachable x r := by
    induction x using (measure ρ).wf.induction with
    | _ x ih =>
      obtain rfl | hx := eq_or_ne x r
      · rfl
      have h : (fromEdgeSet (Phi r f)).Adj x (f x) := ⟨⟨x, hx, rfl⟩, hne x hx⟩
      exact h.reachable.trans (ih _ (hρ x hx))
  have : Nonempty α := ⟨r⟩
  refine ⟨hs, isTree_iff_connected_and_card.2 ⟨⟨fun u v => (hr u).trans (hr v).symm⟩, ?_⟩⟩
  rw [edgeSet_top, Set.subset_compl_iff_disjoint_right] at hs
  rw [edgeSet_fromEdgeSet, sdiff_eq_left.2 hs, Nat.card_coe_set_eq, ncard_Phi hρ,
    Nat.card_eq_fintype_card]
  have := Fintype.card_pos (α := α)
  omega

theorem Phi_inj {r : α} {f g : α → α} (hf : f ∈ Fo {r}ᶜ {r}) (hg : g ∈ Fo {r}ᶜ {r})
    (h : Phi r f = Phi r g) : f = g := by
  obtain ⟨hfr, -⟩ := mem_tree hf
  obtain ⟨hgr, ρ, hρ⟩ := mem_tree hg
  funext x
  induction x using (measure ρ).wf.induction with
  | _ x ih =>
    obtain rfl | hx := eq_or_ne x r
    · rw [hfr, hgr]
    obtain ⟨z, hz, e⟩ : s(x, g x) ∈ Phi r f := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨rfl, h1⟩ | ⟨rfl, h2⟩ := Sym2.eq_iff.1 e
    · exact h1
    have h3 := hρ _ hz
    rw [← ih _ (hρ x hx), h2] at h3
    cases h3.asymm (hρ x hx)

theorem Phi_surj {r : α} {T : Set (Sym2 α)} (hT : T ⊆ (⊤ : SimpleGraph α).edgeSet)
    (htree : (fromEdgeSet T).IsTree) : ∃ f ∈ Fo {r}ᶜ {r}, Phi r f = T := by
  have hp (x) : ∃ p, (x = r → p = r) ∧
      (x ≠ r → (fromEdgeSet T).Adj x p ∧ (fromEdgeSet T).dist p r < (fromEdgeSet T).dist x r) := by
    obtain rfl | hx := eq_or_ne x r
    · exact ⟨x, fun _ => rfl, fun h => (h rfl).elim⟩
    obtain ⟨w, hw⟩ := (htree.1.1 x r).exists_walk_length_eq_dist
    obtain ⟨p, h, q, rfl⟩ := w.exists_eq_cons_of_ne hx
    exact ⟨p, (hx · |>.elim), fun _ => ⟨h, (dist_le q).trans_lt hw.le⟩⟩
  choose f h0 h1 using hp
  have hρ x (hx : x ≠ r) := (h1 x hx).2
  refine ⟨f, mem_Fo.2 ⟨?_, ?_, fun x => (fromEdgeSet T).dist x r,
    fun x hx => hρ x (by simpa using hx)⟩,
    Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · simpa using h0 r rfl
  · simp
  · rintro _ ⟨x, hx, rfl⟩
    exact (h1 x hx).1.1
  have := (isTree_iff_connected_and_card.1 htree).2
  rw [edgeSet_top, Set.subset_compl_iff_disjoint_right] at hT
  rw [edgeSet_fromEdgeSet, sdiff_eq_left.2 hT, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    at this
  rw [ncard_Phi (ρ := fun x => (fromEdgeSet T).dist x r) hρ]
  omega

end OMA.CayleyH2Aux

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1.H2 :=
  fun k hk _ => by
  have r : Fin k := ⟨0, by omega⟩
  refine (congrArg Set.ncard (Set.ext fun T => ?_ :
    _ = OMA.CayleyH2Aux.Phi r '' OMA.CayleyH2Aux.Fo {r}ᶜ {r})).trans ?_
  · exact ⟨fun h => OMA.CayleyH2Aux.Phi_surj h.1 h.2, fun ⟨f, hf, e⟩ => e ▸ by
      obtain ⟨-, ρ, hρ⟩ := OMA.CayleyH2Aux.mem_tree hf
      exact OMA.CayleyH2Aux.Phi_tree hρ⟩
  rw [Set.InjOn.ncard_image fun f hf g hg => OMA.CayleyH2Aux.Phi_inj hf hg, Set.ncard_coe_finset,
    OMA.CayleyH2Aux.card_Fo _ _ _ rfl disjoint_compl_left]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [OMA.CayleyH2Aux.Tc, Finset.card_compl]
