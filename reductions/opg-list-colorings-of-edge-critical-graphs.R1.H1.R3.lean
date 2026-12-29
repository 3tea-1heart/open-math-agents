import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1
import Mathlib

-- Reduction opg-list-colorings-of-edge-critical-graphs.R1.H1.R3 of step opg-list-colorings-of-edge-critical-graphs.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R3

open OMA.S_opg_list_colorings_of_edge_critical_graphs
open Finset
open scoped Classical

/-- Packing problem with no lists. The two parts are large. In every deletion
coloring, every color already occurs next to the hole in the hole's own part.
Seek a matching from each part leaving just D - 1 ordinary colors to assign. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    2 ≤ G.maxDegree → G.maxDegree + 1 < G.edgeFinset.card →
    let R := fun x y : G.edgeSet => x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w)
    ∀ S : Finset G.edgeSet,
      2 * G.maxDegree ≤ S.card + 2 → 2 * G.maxDegree ≤ (univ \ S).card + 2 →
      (∀ (e : G.edgeSet) (c : Sym2 V → Fin G.maxDegree),
        IsProperEdgeColoring (G.deleteEdges {e.val}) c →
        ∀ i : Fin G.maxDegree, ∃ x, R e x ∧ (x ∈ S ↔ e ∈ S) ∧ c x.val = i) →
      ∃ A B : Finset G.edgeSet, A ⊆ S ∧ (∀ x ∈ B, x ∉ S) ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ R x y) ∧
        ∃ c : G.edgeSet → Fin (G.maxDegree - 1),
          ∀ x ∉ A ∪ B, ∀ y ∉ A ∪ B, R x y → c x ≠ c y

/-- The nonuniform case with a distinguished color b. Outside S all lists
are the ordinary palette without b. Every nonempty proper subset of S can
already be handled. At each exceptional edge we have a coloring with exactly
one error and explicit obstructions to both direct changes and two-color
switches. Find a nonempty matching in S whose deletion allows b to be
dropped from the palette altogether. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    2 ≤ G.maxDegree →
    let R := fun x y : G.edgeSet => x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w)
    ∀ (P : Finset ℕ) (b : ℕ) (S : Finset G.edgeSet) (M : G.edgeSet → Finset ℕ),
      P.card = G.maxDegree + 1 → P.card < G.edgeFinset.card → b ∈ P →
      (∃ x, x ∉ S) → (∀ x ∈ S, b ∈ M x) → (∀ x ∉ S, M x = P.erase b) →
      (∀ x, M x ⊆ P) → (∀ x, (M x).card = G.maxDegree) →
      (∃ x ∈ S, ∃ y ∈ S, M x ≠ M y) →
      2 * G.maxDegree ≤ S.card + 2 →
      (∀ a ∈ P, 2 * G.maxDegree ≤ (univ.filter fun x => a ∈ M x).card + 2) →
      (∀ T ⊂ S, T.Nonempty → ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ T then M x else P.erase b)) →
      (∀ e ∈ S, (P.filter fun t => ∀ x, t ∈ M x).card <
          (S.filter fun y => M y = M e).card) →
      (∀ e ∈ S, ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ (∀ x, z x ∈ P) ∧
          z e ∉ M e ∧ (∀ x, x ≠ e → z x ∈ M x) ∧
          (∀ t ∈ M e, ∃ y, R e y ∧ z y = t) ∧
          (∀ t ∈ M e, ∀ K : Finset G.edgeSet, e ∈ K →
            (∀ x ∈ K, ∀ y, R x y → (z y = z e ∨ z y = t) → y ∈ K) →
            ∃ y ∈ K, y ≠ e ∧ ((z y = z e ∧ t ∉ M y) ∨ (z y = t ∧ z e ∉ M y)))) →
      ∃ A ⊆ S, A.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) ∧
        ∃ z : G.edgeSet → ℕ, (∀ x ∉ A, ∀ y ∉ A, R x y → z x ≠ z y) ∧
          ∀ x ∉ A, z x ∈ (M x).erase b

/-!
Permuting colors after deleting an edge

Fix a spare color b and an edge e allowing b. Color the graph minus e with D
colors. For each other edge allowing b, record a cell (its old color, its
unique forbidden ordinary color). A permutation which avoids these cells
allows us to give b to e. We may also hit a single cell away from the
neighbors of e, since all edges in that cell have the same old color.
-/

namespace Cell
variable {D : ℕ}

/-- A Hall obstruction contains a rectangle whose side lengths sum to at
least D + 1. If both are at least two it has at least 2D - 2 cells. -/
lemma stripe (B : Finset (Fin D × Fin D)) (small : B.card + 2 < 2*D)
    (ban : ¬∃ σ : Fin D → Fin D, Function.Injective σ ∧ ∀ i, (i,σ i) ∉ B) :
    ∃ X ⊆ B, X.card = D ∧
      ((∃ i, X = {i} ×ˢ univ) ∨ (∃ j, X = univ ×ˢ {j})) := by
  let L := fun i : Fin D => univ.filter fun j : Fin D => (i,j) ∉ B
  have fail : ¬∀ S : Finset (Fin D), S.card ≤ (S.biUnion L).card := by
    intro h
    obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp h
    exact ban ⟨f,inj,fun i => (mem_filter.mp (mem i)).2⟩
  push Not at fail
  obtain ⟨S,hS⟩ := fail
  let T := univ \ S.biUnion L
  have sub : S ×ˢ T ⊆ B := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    by_contra v
    exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,v⟩⟩)
  have u : (univ : Finset (Fin D)).card = D := by simp
  have sz : T.card = D - (S.biUnion L).card := by
    rw [card_sdiff_of_subset (subset_univ _),u]
  have ls := card_le_card (subset_univ S)
  have lt := card_le_card (subset_univ T)
  rw [u] at ls lt
  have large : D < S.card + T.card := by omega
  refine ⟨_,sub,?_⟩
  by_cases a : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp a
    rw [card_singleton] at large
    have t : T = univ := eq_of_subset_of_card_le (subset_univ _) (by omega)
    exact ⟨by simp [t],.inl ⟨i,by rw [t]⟩⟩
  by_cases b : T.card = 1
  · obtain ⟨j,hj⟩ := card_eq_one.mp b
    have s : S = univ := eq_of_subset_of_card_le (subset_univ _) (by omega)
    exact ⟨by simp [s,hj],.inr ⟨j,by rw [s,hj]⟩⟩
  have prod := card_le_card sub
  rw [card_product] at prod
  have h : 2*S.card + 2*T.card ≤ S.card*T.card + 4 := by
    nlinarith only [Nat.mul_le_mul_left (S.card-2) (show 2 ≤ T.card by omega),
      show 2 ≤ S.card by omega, show S.card= S.card-2+2 by omega]
  omega

lemma crossing (X Y : Finset (Fin D × Fin D))
    (a : (∃ i, X = {i} ×ˢ univ) ∨ (∃ j, X = univ ×ˢ {j}))
    (b : (∃ i, Y = {i} ×ˢ univ) ∨ (∃ j, Y = univ ×ˢ {j}))
    (ne : X ≠ Y) : (X ∩ Y).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨i,j⟩ h ⟨k,l⟩ g
  rcases a with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases b with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
    simp only [mem_inter,mem_product,mem_singleton,mem_univ,true_and,and_true] at h g <;>
    obtain ⟨rfl,rfl⟩ := h <;> simp_all

/-- The only possible obstruction in a sparse matrix is a full row or
column. Deleting one unprotected cell of it destroys the obstruction.
Two different full lines would already have at least 2D - 1 cells. -/
lemma single_cell (B A : Finset (Fin D × Fin D))
    (small : B.card + 2 < 2*D) (localSize : A.card < D) :
    ∃ σ : Fin D → Fin D, Function.Injective σ ∧
      (∀ i, (i,σ i) ∉ B) ∨
      Function.Injective σ ∧ ∃ p ∈ B, p ∉ A ∧ ∀ i, (i,σ i) ∈ B → (i,σ i) = p := by
  by_cases ban : ∃ σ : Fin D → Fin D, Function.Injective σ ∧ ∀ i, (i,σ i) ∉ B
  · obtain ⟨σ,ha⟩ := ban
    exact ⟨σ,.inl ha⟩
  obtain ⟨X,hx,hcx,dx⟩ := stripe B small ban
  obtain ⟨p,hp,notA⟩ := exists_mem_notMem_of_card_lt_card (localSize.trans_eq hcx.symm)
  by_cases q : ∃ σ : Fin D → Fin D, Function.Injective σ ∧ ∀ i, (i,σ i) ∉ B.erase p
  · obtain ⟨σ,inj,ok⟩ := q
    exact ⟨σ,.inr ⟨inj,p,hx hp,notA,fun i h => by
      by_contra n
      exact ok i (mem_erase.mpr ⟨n,h⟩)⟩⟩
  have size : (B.erase p).card + 2 < 2*D := by
    have a := card_le_card (erase_subset p B)
    omega
  obtain ⟨Y,hy,hcy,dy⟩ := stripe _ size q
  have ne : X ≠ Y := by
    rintro rfl
    exact (mem_erase.mp (hy hp)).1 rfl
  have cross := crossing X Y dx dy ne
  have both := card_union_add_card_inter X Y
  have lim := card_le_card (union_subset hx (hy.trans (erase_subset _ _)))
  omega

end Cell
namespace Sparse

lemma between {V : Type} [DecidableEq V] (e f : Sym2 V)
    (H : ¬ ∃ a b c : V, e = s(a,b) ∧ f = s(a,c))
    (C : Finset (Sym2 V))
    (ht : ∀ g ∈ C, (∃ a b c, e = s(a,b) ∧ g = s(a,c)) ∧
      (∃ v w u, f = s(v,w) ∧ g = s(v,u))) : C.card ≤ 4 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
  induction f using Sym2.inductionOn with
  | _ z w =>
  have sub : C ⊆ {s(x,z),s(x,w),s(y,z),s(y,w)} := by
    intro g hg
    obtain ⟨⟨a,b,c,he,hg₁⟩,⟨v,t,u,hf,hg₂⟩⟩ := ht g hg
    have av : a ≠ v := by
      rintro rfl
      exact H ⟨a,b,t,he,hf⟩
    have e1 : x = a ∨ y = a := by
      simp at he
      tauto
    have f1 : z = v ∨ w = v := by
      simp at hf
      tauto
    have e2 := hg₁.symm.trans hg₂
    simp [av] at e2
    have eq : c = v := e2.2
    rw [hg₁,eq]
    simp only [mem_insert,mem_singleton]
    rcases e1 with rfl | rfl <;> rcases f1 with rfl | rfl <;> simp
  have a := card_insert_le s(x,z) ({s(x,w),s(y,z),s(y,w)} : Finset (Sym2 V))
  have b := card_insert_le s(x,w) ({s(y,z),s(y,w)} : Finset (Sym2 V))
  have c := card_insert_le s(y,z) ({s(y,w)} : Finset (Sym2 V))
  rw [card_singleton] at c
  exact (card_le_card sub).trans (by omega)

/-- In the line graph, two nonadjacent vertices have at most four common
neighbors. Their neighborhood union also misses both vertices. -/
lemma two_neighbors {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset G.edgeSet) (e f : G.edgeSet) (he : e ∈ S) (hf : f ∈ S)
    (hne : e ≠ f) (R : G.edgeSet → G.edgeSet → Prop) [DecidableRel R]
    (hR : ∀ x y, R x y ↔ x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w))
    (h : ¬R e f) : (S.filter (R e)).card + (S.filter (R f)).card ≤ S.card + 2 := by
  let A := S.filter (R e)
  let B := S.filter (R f)
  have hf' : ¬ R f e := by
    intro p
    obtain ⟨_,u,v,w,hx,hy⟩ := (hR _ _).mp p
    exact h ((hR _ _).mpr ⟨hne,u,w,v,hy,hx⟩)
  have sub : A ∪ B ⊆ (S.erase e).erase f := by
    intro x hx
    rcases mem_union.mp hx with a|b
    · obtain ⟨xs,rx⟩ := mem_filter.mp a
      exact mem_erase.mpr ⟨by rintro rfl; exact h rx,
        mem_erase.mpr ⟨((hR _ _).mp rx).1.symm,xs⟩⟩
    · obtain ⟨xs,rx⟩ := mem_filter.mp b
      exact mem_erase.mpr ⟨((hR _ _).mp rx).1.symm,
        mem_erase.mpr ⟨by rintro rfl; exact hf' rx,xs⟩⟩
  have ub := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hf⟩), card_erase_of_mem he] at ub
  have both : (A ∩ B).card ≤ 4 := by
    rw [← card_image_of_injective _ (Subtype.val_injective : Function.Injective (Subtype.val : G.edgeSet → Sym2 V))]
    apply between e.val f.val (fun p => h ((hR _ _).mpr ⟨hne,p⟩))
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨l,r⟩ := mem_inter.mp hx
    exact ⟨((hR _ _).mp (mem_filter.mp l).2).2,((hR _ _).mp (mem_filter.mp r).2).2⟩
  have sz := one_lt_card.mpr ⟨e,he,f,hf,hne⟩
  change A.card + B.card ≤ S.card + 2
  rw [← card_union_add_card_inter]
  omega

end Sparse
namespace Repair
variable {D : ℕ}
section Coloring
variable {W : Type} [DecidableEq W] (R : W → W → Prop) [DecidableRel R]
  (S : Finset W) (f : W → Fin D)

lemma repair_matching
    (hs : ∀ x y, R x y → R y x) (hi : ∀ x, ¬ R x x)
    (e : W) (he : e ∈ S)
    (c : W → Fin D) (hc : ∀ x y, x ≠ e → y ≠ e → R x y → c x ≠ c y)
    (few : S.card + 2 ≤ 2*D)
    (low : (S.filter (R e)).card < D) :
    ∃ g : W → Option (Fin D), (∀ x y, R x y → g x ≠ g y) ∧
      (∀ x, g x = none → x ∈ S) ∧ (∀ x ∈ S, g x ≠ some (f x)) := by
  let mk := fun x : W => (c x, f x)
  let B := (S.erase e).image mk
  let A := (S.filter (R e)).image mk
  have lim : B.card + 2 < 2*D := by
    have h : B.card ≤ (S.erase e).card := card_image_le
    rw [card_erase_of_mem he] at h
    have t := card_pos.mpr (show S.Nonempty from ⟨e,he⟩)
    omega
  obtain ⟨σ,which⟩ := Cell.single_cell B A lim (lt_of_le_of_lt card_image_le low)
  have inj : Function.Injective σ := which.elim And.left And.left
  let M := fun x => x = e ∨ (x ∈ S ∧ σ (c x) = f x)
  have hit (x : W) (h : M x) (ne : x ≠ e) : (c x,σ (c x)) ∈ B := by
    obtain ⟨m,p⟩ := h.resolve_left ne
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,m⟩,Prod.ext rfl p.symm⟩
  have free : ∀ x, M x → ¬ R e x := by
    intro x hx h
    have ne : x ≠ e := by rintro rfl; exact hi _ h
    have t := hit x hx ne
    rcases which with ⟨_,no⟩ | ⟨_,p,_,miss,one⟩
    · exact no _ t
    obtain ⟨m,q⟩ := hx.resolve_left ne
    exact miss (mem_image.mpr ⟨x,mem_filter.mpr ⟨m,h⟩,
      (show mk x = (c x,σ (c x)) from Prod.ext rfl q.symm).trans (one _ t)⟩)
  have independent : ∀ x y, M x → M y → R x y → False := by
    intro x y hx hy h
    have hx' : x ≠ e := by rintro rfl; exact free _ hy h
    have hy' : y ≠ e := by rintro rfl; exact free _ hx (hs _ _ h)
    rcases which with ⟨_,no⟩ | ⟨_,p,_,_,one⟩
    · exact no _ (hit x hx hx')
    exact hc x y hx' hy' h (congrArg Prod.fst
      ((one _ (hit x hx hx')).trans (one _ (hit y hy hy')).symm))
  refine ⟨fun x => if M x then none else some (σ (c x)), ?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : M x
    · have hy : ¬ M y := fun hy => independent _ _ hx hy h
      simp [hx,hy]
    · by_cases hy : M y
      · simp [hx,hy]
      · have ne := inj.ne (hc x y (fun e => hx (.inl e)) (fun e => hy (.inl e)) h)
        simp [hx,hy,ne]
  · intro x h
    by_cases hx : M x
    · exact Or.elim hx (fun y => y.symm ▸ he) And.left
    · simp [hx] at h
  · intro x hx
    by_cases a : M x
    · simp [a]
    · simp [a, show σ (c x) ≠ f x from fun h => a (.inr ⟨hx,h⟩)]

end Coloring
lemma repair_lists {W : Type} [DecidableEq W] [Fintype W] (R : W → W → Prop) [DecidableRel R]
    (hs : ∀ x y, R x y → R y x) (hi : ∀ x, ¬ R x x)
    (P : Finset ℕ) (b : ℕ) (hb : b ∈ P) (hP : P.card = D+1)
    (L : W → Finset ℕ) (hL : ∀ x, L x ⊆ P) (hl : ∀ x, (L x).card = D)
    (e : W) (he : b ∈ L e)
    (c : W → Fin D) (hc : ∀ x y, x ≠ e → y ≠ e → R x y → c x ≠ c y) :
    let S := univ.filter fun x => b ∈ L x
    S.card + 2 ≤ 2*D → (S.filter (R e)).card < D →
      ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x := by
  classical
  let S : Finset W := univ.filter (fun x => b ∈ L x)
  have memS (x : W) : x ∈ S ↔ b ∈ L x := by simp [S]
  have hp : ∀ x, ∃ a, P \ L x = {a} := by
    intro x
    apply card_eq_one.mp
    rw [card_sdiff_of_subset (hL x),hP,hl]
    omega
  choose avoid hav using hp
  have eq (x : W) : L x = P.erase (avoid x) := by
    ext a
    have h : a ∈ P ∧ a ∉ L x ↔ a = avoid x := by
      rw [← mem_sdiff, hav, mem_singleton]
    rw [mem_erase]
    exact ⟨fun u => ⟨fun v => (h.mpr v).2 u, hL x u⟩,
      fun ⟨v,u⟩ => Classical.byContradiction (fun t => v (h.mp ⟨u,t⟩))⟩
  let Q := P.erase b
  let E : Fin D ≃ Q := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]
    simp [Q, card_erase_of_mem hb, hP])
  have imp (x : W) (hx : x ∈ S) : avoid x ∈ Q := by
    have h : avoid x ∈ P \ L x := by rw [hav]; simp
    exact mem_erase.mpr ⟨fun a => (mem_sdiff.mp h).2 (a.symm ▸ (memS x).mp hx),
      (mem_sdiff.mp h).1⟩
  let f (x : W) := if hx : x ∈ S then E.symm ⟨avoid x,imp x hx⟩ else c x
  have hf (x : W) (hx : x ∈ S) : (E (f x)).val = avoid x := by
    simp [f,hx]
  intro _ few low
  obtain ⟨g,hg,hn,ho⟩ := repair_matching R S f hs hi e ((memS e).mpr he) c hc few low
  let val : Option (Fin D) → ℕ := fun u => u.elim b (fun j => (E j).val)
  have inj : Function.Injective val := by
    intro a y h
    cases a with
    | none =>
      cases y with
      | none => rfl
      | some j => exact False.elim ((mem_erase.mp (E j).property).1 h.symm)
    | some k =>
      cases y with
      | none => exact False.elim ((mem_erase.mp (E k).property).1 h)
      | some j => exact congrArg some (E.injective (Subtype.ext h))
  refine ⟨fun x => val (g x), fun x y r => inj.ne (hg _ _ r), ?_⟩
  intro x
  change val (g x) ∈ L x
  cases hx : g x with
  | none => exact (memS x).mp (hn x hx)
  | some j =>
    change (E j).val ∈ L x
    by_contra h
    have hj : (E j).val ∈ P \ L x :=
      mem_sdiff.mpr ⟨(mem_erase.mp (E j).property).2,h⟩
    rw [hav,mem_singleton] at hj
    have hxs : x ∈ S := by
      rw [memS,eq,mem_erase]
      exact ⟨by rw [← hj]; exact (mem_erase.mp (E j).property).1.symm,hb⟩
    exact ho x hxs (hx.trans (congrArg some (E.injective
      (Subtype.ext (hj.trans (hf x hxs).symm)))))

open OMA.S_opg_list_colorings_of_edge_critical_graphs
section Edge
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
lemma on_edges (R : G.edgeSet → G.edgeSet → Prop)
    (hR : ∀ e f, R e f ↔ e ≠ f ∧ ∃ u v w : V, e.val = s(u,v) ∧ f.val = s(u,w))
    (L : Sym2 V → Finset ℕ) (z : G.edgeSet → ℕ)
    (proper : ∀ e f, R e f → z e ≠ z f) (allowed : ∀ e, z e ∈ L e.val) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
  let c (x : Sym2 V) := if h : x ∈ G.edgeSet then z ⟨x,h⟩ else 0
  refine ⟨c, ?_, fun x hx => ?_⟩
  · intro u v w huv huw hne
    let x : G.edgeSet := ⟨s(u,v),huv⟩
    let y : G.edgeSet := ⟨s(u,w),huw⟩
    have xy : x ≠ y := by
      intro he
      have eq : s(u,v) = s(u,w) := congrArg Subtype.val he
      simp at eq
      exact hne (eq.elim id (fun p => p.2.trans p.1))
    have rel := (hR x y).mpr ⟨xy,u,v,w,rfl,rfl⟩
    have ax : c x.val = z x := by simp [c,x.property]
    have ay : c y.val = z y := by simp [c,y.property]
    change c x.val ≠ c y.val
    rw [ax,ay]
    exact proper _ _ rel
  · simpa [c,hx] using allowed ⟨x,hx⟩

omit [DecidableEq V] in
lemma delete_proper (R : G.edgeSet → G.edgeSet → Prop)
    (hR : ∀ e f, R e f ↔ e ≠ f ∧ ∃ u v w : V, e.val = s(u,v) ∧ f.val = s(u,w))
    (e : G.edgeSet) (c : Sym2 V → Fin G.maxDegree)
    (hp : IsProperEdgeColoring (G.deleteEdges {e.val}) c) :
    ∀ x y : G.edgeSet, x ≠ e → y ≠ e → R x y → c x.val ≠ c y.val := by
  intro x y hx hy hxy
  obtain ⟨ne,u,v,w,hxv,hyw⟩ := (hR x y).mp hxy
  have adj (q : G.edgeSet) (hq : q ≠ e) (v : V) (hv : q.val = s(u,v)) :
      (G.deleteEdges {e.val}).Adj u v := by
    have h : G.Adj u v := by
      change s(u,v) ∈ G.edgeSet
      rw [← hv]
      exact q.property
    exact ⟨h,fun r => hq (Subtype.ext (hv.trans (Set.mem_singleton_iff.mp r.1)))⟩
  have vw : v ≠ w := by
    rintro rfl
    exact ne (Subtype.ext (hxv.trans hyw.symm))
  rw [hxv,hyw]
  exact hp u v w (adj x hx v hxv) (adj y hy w hyw) vw

end Edge

/-- If b occurs on at most 2D - 3 edges, the cell argument forces each
such edge in a bad instance to have at least D neighbors allowing b.
The two-neighborhood bound now forces a clique. Coloring off one edge
bounds its size by D + 1, so we can delete an outside edge and get the
contradiction by coloring the entire clique with D colors. -/
theorem hall_rare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset ℕ) (hP : P.card = G.maxDegree+1)
    (L : G.edgeSet → Finset ℕ) (hL : ∀ x, L x ⊆ P)
    (hl : ∀ x, (L x).card = G.maxDegree)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (many : P.card < G.edgeFinset.card) (b : ℕ)
    (present : ∃ e, b ∈ L e)
    (sparse : (univ.filter fun x : G.edgeSet => b ∈ L x).card + 2 < 2*G.maxDegree) :
    let R := fun x y : G.edgeSet => x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w)
    ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x := by
  intro _
  by_contra bad
  obtain ⟨q,hb⟩ := present
  let S := univ.filter fun x : G.edgeSet => b ∈ L x
  let R := fun x y : G.edgeSet => x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w)
  have hs : ∀ x y, R x y → R y x := by
    rintro x y ⟨ne,u,v,w,hx,hy⟩
    exact ⟨ne.symm,u,w,v,hy,hx⟩
  have high (x : G.edgeSet) (hx : x ∈ S) : G.maxDegree ≤ (S.filter (R x)).card := by
    by_contra! low
    obtain ⟨c,hc⟩ := del x.val x.property
    obtain ⟨z,hz,allow⟩ := repair_lists R hs (fun _ h => h.1 rfl)
      P b (hL _ hb) hP L hL hl x (mem_filter.mp hx).2 (fun x => c x.val)
      (delete_proper G R (fun _ _ => Iff.rfl) x c hc) sparse.le low
    exact bad ⟨z,hz,allow⟩
  have complete (x : G.edgeSet) (hx : x ∈ S) (y : G.edgeSet) (hy : y ∈ S) (ne : x ≠ y) : R x y := by
    by_contra n
    have l := high x hx
    have r := high y hy
    have a := Sparse.two_neighbors G S x y hx hy ne R (fun _ _ => Iff.rfl) n
    change S.card + 2 < 2*G.maxDegree at sparse
    omega
  let e : G.edgeSet := q
  have he : e ∈ S := mem_filter.mpr ⟨mem_univ _,hb⟩
  have min_size : G.maxDegree + 1 ≤ S.card := by
    have sub : S.filter (R e) ⊆ S.erase e := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2.1.symm,(mem_filter.mp hx).1⟩
    have a := (high e he).trans (card_le_card sub)
    rw [card_erase_of_mem he] at a
    have t := card_pos.mpr (show S.Nonempty from ⟨e,he⟩)
    omega
  have bound : S.card ≤ G.maxDegree+1 := by
    obtain ⟨c,hc⟩ := del e.val e.property
    have proper := delete_proper G R (fun _ _ => Iff.rfl) e c hc
    have inj : Set.InjOn (fun x : G.edgeSet => c x.val) ↑(S.erase e) := by
      intro x hx y hy same
      obtain ⟨hx',hx⟩ := mem_erase.mp hx
      obtain ⟨hy',hy⟩ := mem_erase.mp hy
      by_contra ne
      exact proper x y hx' hy' (complete x hx y hy ne) same
    have upper : (S.erase e).card ≤ (univ : Finset (Fin G.maxDegree)).card :=
      card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
    rw [card_univ,Fintype.card_fin,card_erase_of_mem he] at upper
    omega
  have lt : S.card < (univ : Finset G.edgeSet).card := by
    rw [card_univ, ← SimpleGraph.edgeFinset_card]
    exact lt_of_le_of_lt (bound.trans hP.ge) many
  obtain ⟨out,_,hout⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨c,hc⟩ := del out.val out.property
  have proper := delete_proper G R (fun _ _ => Iff.rfl) out c hc
  have inj : Set.InjOn (fun x : G.edgeSet => c x.val) ↑S := by
    intro x hx y hy same
    by_contra ne
    exact proper x y (by rintro rfl; exact hout hx) (by rintro rfl; exact hout hy)
      (complete x hx y hy ne) same
  have upper : S.card ≤ (univ : Finset (Fin G.maxDegree)).card :=
    card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_fin] at upper
  omega

end Repair

namespace ListWitness
variable {W : Type} [DecidableEq W] [Fintype W]

/-- Keep the lists on a minimal nonempty set S of edges allowing b.
Give every other edge the same D ordinary colors. -/
lemma shrink (P : Finset ℕ) (b : ℕ) (L : W → Finset ℕ)
    (R : W → W → Prop)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ (∀ x, z x ∈ L x))
    (has : ∃ x, b ∈ L x) (hout : ∀ x, b ∉ L x → L x = P.erase b) :
    ∃ S : Finset W, S.Nonempty ∧ (∀ x ∈ S, b ∈ L x) ∧
      (¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ S then L x else P.erase b)) ∧
      ∀ T ⊂ S, T.Nonempty → ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ T then L x else P.erase b) := by
  let A := univ.filter fun x => b ∈ L x
  let works (T : Finset W) := ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ T then L x else P.erase b)
  let C := A.powerset.filter fun T => T.Nonempty ∧ ¬ works T
  have member : A ∈ C := by
    obtain ⟨e,he⟩ := has
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩,?_⟩
    rintro ⟨z,hz,good⟩
    apply bad
    refine ⟨z,hz,fun x => ?_⟩
    by_cases hx : b ∈ L x
    · simpa [A,hx] using good x
    · rw [hout x hx]
      simpa [A,hx] using good x
  obtain ⟨S,h,min⟩ := exists_min_image C card ⟨A,member⟩
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
  have sub := mem_powerset.mp h1
  refine ⟨S,h2,fun x hx => (mem_filter.mp (sub hx)).2,h3,?_⟩
  intro T ht non
  by_contra no
  exact (card_lt_card ht).not_ge (min T (mem_filter.mpr
    ⟨mem_powerset.mpr (ht.1.trans sub),non,no⟩))

omit [Fintype W] in
lemma witnesses (P : Finset ℕ) (b : ℕ) (L : W → Finset ℕ)
    (sub : ∀ x, L x ⊆ P)
    (R : W → W → Prop) (S : Finset W) (big : 1 < S.card)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ S then L x else P.erase b))
    (smaller : ∀ T ⊂ S, T.Nonempty → ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ T then L x else P.erase b)) (e : W) (he : e ∈ S) :
    ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ (∀ x, z x ∈ P) ∧
        z e ∉ L e ∧ ∀ x, x ≠ e → z x ∈ (if x ∈ S then L x else P.erase b) := by
  obtain ⟨z,hz,m⟩ := smaller (S.erase e) (erase_ssubset he)
    (card_pos.mp (by rw [card_erase_of_mem he]; omega))
  have away (x : W) (h : x ≠ e) : z x ∈ (if x ∈ S then L x else P.erase b) := by
    simpa [h] using m x
  refine ⟨z,hz,fun x => ?_,?_,away⟩
  · have a := m x
    split at a
    · exact sub _ a
    · exact (mem_erase.mp a).2
  · intro t
    apply bad
    refine ⟨z,hz,fun x => ?_⟩
    by_cases eq : x = e
    · simpa [eq,he] using t
    · exact away x eq

omit [Fintype W] in
/-- A switch on any closed two-color component through the error must
introduce a different error. -/
lemma locked (R : W → W → Prop) (hs : ∀ x y, R x y → R y x)
    (L : W → Finset ℕ)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x)
    (e : W) (z : W → ℕ) (proper : ∀ x y, R x y → z x ≠ z y)
    (ok : ∀ x, x ≠ e → z x ∈ L x)
    (t : ℕ) (ht : t ∈ L e) (K : Finset W) (he : e ∈ K)
    (closed : ∀ x ∈ K, ∀ y, R x y → (z y = z e ∨ z y = t) → y ∈ K) :
    ∃ y ∈ K, y ≠ e ∧ ((z y = z e ∧ t ∉ L y) ∨ (z y = t ∧ z e ∉ L y)) := by
  by_contra! no
  let s := Equiv.swap (z e) t
  have sep (x y : W) (hx : x ∈ K) (hy : y ∉ K) (xy : R x y) : s (z x) ≠ z y := by
    have one : z y ≠ z e := fun h => hy (closed x hx y xy (.inl h))
    have two : z y ≠ t := fun h => hy (closed x hx y xy (.inr h))
    have fix : s (z y) = z y := Equiv.swap_apply_of_ne_of_ne one two
    exact (s.injective.ne (proper x y xy)).trans_eq fix
  apply bad
  refine ⟨fun x => if x ∈ K then s (z x) else z x,?_,?_⟩
  · intro x y h
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simpa only [if_pos hx,if_pos hy] using s.injective.ne (proper x y h)
    · simpa only [if_pos hx,if_neg hy] using sep x y hx hy h
    · simpa only [if_neg hx,if_pos hy] using (sep y x hy hx (hs x y h)).symm
    · simpa only [if_neg hx,if_neg hy] using proper x y h
  · intro x
    change (if x ∈ K then s (z x) else z x) ∈ L x
    by_cases hx : x ∈ K
    · rw [if_pos hx]
      by_cases eq : x = e
      · simpa [eq,s] using ht
      by_cases a : z x = z e
      · simpa [s,a] using (no x hx eq).1 a
      by_cases b : z x = t
      · simpa [s,b] using (no x hx eq).2 b
      rw [show s (z x) = z x from Equiv.swap_apply_of_ne_of_ne a b]
      exact ok x eq
    · rw [if_neg hx]
      exact ok x (by rintro rfl; exact hx he)

omit [Fintype W] [DecidableEq W] in
lemma list_eq {P L : Finset ℕ} {a D : ℕ} (hP : P.card = D+1) (hs : L ⊆ P)
    (size : L.card = D) (mem : a ∈ P) (miss : a ∉ L) : L = P.erase a := by
  apply eq_of_subset_of_card_le _ (by rw [card_erase_of_mem mem,hP,size]; omega)
  exact fun t ht => mem_erase.mpr ⟨by rintro rfl; exact miss ht,hs ht⟩

/-- Every universally available color t needs its own blocking edge.
That edge has color t and forbids the erroneous color at e, so its list
coincides with the one at e. The edge e gives the strict inequality. -/
lemma repeat_list {D : ℕ} (P : Finset ℕ) (hp : P.card = D+1)
    (R : W → W → Prop) (hs : ∀ x y, R x y → R y x)
    (L : W → Finset ℕ) (sub : ∀ x, L x ⊆ P)
    (size : ∀ x, (L x).card = D)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x)
    (e : W) (z : W → ℕ) (proper : ∀ x y, R x y → z x ≠ z y)
    (pal : ∀ x, z x ∈ P) (err : z e ∉ L e)
    (ok : ∀ x, x ≠ e → z x ∈ L x) :
    (P.filter fun t => ∀ x, t ∈ L x).card < (univ.filter fun y => L y = L e).card := by
  let A := univ.filter fun y => L y = L e
  let C := P.filter fun t => ∀ x, t ∈ L x
  have cover : C ⊆ (A.erase e).image z := by
    intro t ht
    have mem := (mem_filter.mp ht).2
    obtain ⟨y,_,ne,block⟩ := locked R hs L bad e z proper ok t (mem e)
      univ (mem_univ _) (by intros; exact mem_univ _)
    rcases block with ⟨_,no⟩|⟨eq,no⟩
    · exact False.elim (no (mem y))
    have same : L y = L e :=
      (list_eq hp (sub y) (size y) (pal e) no).trans
        (list_eq hp (sub e) (size e) (pal e) err).symm
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,same⟩⟩,eq⟩
  exact lt_of_le_of_lt ((card_le_card cover).trans card_image_le)
    (card_lt_card (erase_ssubset (mem_filter.mpr ⟨mem_univ _,rfl⟩ : e ∈ A)))

lemma degree_lock (R : W → W → Prop) (hs : ∀ x y, R x y → R y x)
    (hi : ∀ x, ¬ R x x)
    (L : W → Finset ℕ)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x)
    (e : W) (z : W → ℕ) (proper : ∀ x y, R x y → z x ≠ z y)
    (ok : ∀ x, x ≠ e → z x ∈ L x) :
    ∀ t ∈ L e, ∃ y, R e y ∧ z y = t := by
  intro t ht
  by_contra! no
  apply bad
  refine ⟨fun x => if x = e then t else z x,?_,?_⟩
  · intro x y h
    by_cases hx : x = e
    · subst x
      have hy : y ≠ e := by rintro rfl; exact hi _ h
      simpa [hy] using (no _ h).symm
    by_cases hy : y = e
    · subst y
      simpa [hx] using no _ (hs x e h)
    simpa [hx,hy] using proper _ _ h
  · intro x
    by_cases h : x = e
    · simpa [h] using ht
    · simpa [h] using ok _ h

end ListWitness
namespace Repair
open OMA.S_opg_list_colorings_of_edge_critical_graphs
open ListWitness

theorem thin {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : 2 ≤ G.maxDegree)
    (P : Finset ℕ) (hP : P.card = G.maxDegree+1)
    (L : G.edgeSet → Finset ℕ) (hL : ∀ x, L x ⊆ P)
    (hl : ∀ x, (L x).card = G.maxDegree)
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (many : P.card < G.edgeFinset.card) (b : ℕ) (hb : b ∈ P)
    (present : ∃ e, b ∈ L e) :
    let R := fun x y : G.edgeSet => x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w)
    (¬ ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x) →
    ∃ S : Finset G.edgeSet, (∀ x ∈ S, b ∈ L x) ∧ 2*G.maxDegree ≤ S.card+2 ∧
      let M := fun x => if x ∈ S then L x else P.erase b
      (∀ x, M x ⊆ P) ∧ (∀ x, (M x).card = G.maxDegree) ∧
      (¬ ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ M x) ∧
      (∀ T ⊂ S, T.Nonempty → ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧
        ∀ x, z x ∈ (if x ∈ T then M x else P.erase b)) ∧
      (∀ e ∈ S, (P.filter fun t => ∀ x, t ∈ M x).card <
          (S.filter fun y => M y = M e).card) ∧
      (∀ e ∈ S, ∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ (∀ x, z x ∈ P) ∧
          z e ∉ M e ∧ (∀ x, x ≠ e → z x ∈ M x) ∧
          (∀ t ∈ M e, ∃ y, R e y ∧ z y = t) ∧
          (∀ t ∈ M e, ∀ K : Finset G.edgeSet, e ∈ K →
            (∀ x ∈ K, ∀ y, R x y → (z y = z e ∨ z y = t) → y ∈ K) →
            ∃ y ∈ K, y ≠ e ∧ ((z y = z e ∧ t ∉ M y) ∨ (z y = t ∧ z e ∉ M y)))) := by
  intro R bad
  have hs : ∀ x y, R x y → R y x := by
    rintro x y ⟨ne,u,v,w,hx,hy⟩
    exact ⟨ne.symm,u,w,v,hy,hx⟩
  obtain ⟨S,ne,can,fail,sh⟩ := shrink P b L R bad present
    (fun x m => list_eq hP (hL x) (hl x) hb m)
  let M := fun x => if x ∈ S then L x else P.erase b
  have sub : ∀ x, M x ⊆ P := by
    intro x
    unfold M
    split
    · exact hL x
    · exact erase_subset _ _
  have sz : ∀ x, (M x).card = G.maxDegree := by
    intro x
    unfold M
    split
    · exact hl x
    · rw [card_erase_of_mem hb,hP]; omega
  have key (x) : b ∈ M x ↔ x ∈ S := by
    by_cases h : x ∈ S
    · simp [M,h,can x h]
    · simp [M,h]
  have support : 2 * G.maxDegree ≤ S.card + 2 := by
    by_contra! lt
    obtain ⟨x,hx⟩ := ne
    apply fail
    apply hall_rare G P hP M sub sz del many b ⟨x,(key x).mpr hx⟩
    simpa only [show (univ.filter fun e => b ∈ M e) = S by ext e; simp [key]] using lt
  have big : 1 < S.card := by omega
  refine ⟨S,can,support,sub,sz,fail,?_,?_,?_⟩
  · intro T ht hn
    obtain ⟨z,hz,h⟩ := sh T ht hn
    refine ⟨z,hz,fun x => ?_⟩
    by_cases hx : x ∈ T
    · simpa only [M,if_pos hx,if_pos (ht.1 hx)] using h x
    · simpa only [if_neg hx] using h x
  · intro e he
    obtain ⟨z,hz,hp,err,ok⟩ := witnesses P b L hL R S big fail sh e he
    have wrong : z e ∉ M e := by simpa only [M,if_pos he] using err
    have eq : (univ.filter fun y => M y = M e) = (S.filter fun y => M y = M e) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨(key y).mp (by rw [h]; exact (key e).mpr he),h⟩,And.right⟩
    rw [← eq]
    exact repeat_list P hP R hs M sub sz fail e z hz hp wrong ok
  · intro e he
    obtain ⟨z,hz,hp,err,ok⟩ := witnesses P b L hL R S big fail sh e he
    have wrong : z e ∉ M e := by simpa only [M,if_pos he] using err
    exact ⟨z,hz,hp,wrong,ok,degree_lock R hs (fun _ h => h.1 rfl) M fail e z hz ok,
      locked R hs M fail e z hz ok⟩

end Repair

namespace Binary
variable {W : Type} [DecidableEq W] {D : ℕ}

/-- If one deletion color is absent from the same-part neighborhood,
rename it to the color forbidden in this part. Put b on e and on every
edge of that color in the part. The selected edges form a matching. -/
lemma forced (R : W → W → Prop) (hs : ∀ x y, R x y → R y x)
    (hi : ∀ x, ¬ R x x) (P : Finset ℕ) (hp : P.card = D+1)
    (a b : ℕ) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (L : W → Finset ℕ) (either : ∀ x, L x = P.erase a ∨ L x = P.erase b)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x)
    (e : W) (he : L e = P.erase a)
    (c : W → Fin D) (proper : ∀ x y, x ≠ e → y ≠ e → R x y → c x ≠ c y) (i : Fin D) :
    ∃ x, R e x ∧ L x = L e ∧ c x = i := by
  by_contra no
  let Q := P.erase b
  let E : Fin D ≃ Q := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]
    simp [Q,card_erase_of_mem hb,hp])
  let j := E.symm ⟨a,mem_erase.mpr ⟨ne,ha⟩⟩
  let f := (Equiv.swap i j).trans E
  have key : (f i).val = a := by simp [f,j]
  let pick (x : W) := x = e ∨ (L x = L e ∧ c x = i)
  have free (x : W) (hx : pick x) (h : R e x) : False := by
    rcases hx with rfl|⟨u,v⟩
    · exact hi _ h
    exact no ⟨x,h,u,v⟩
  have independent (x y : W) (hx : pick x) (hy : pick y) (h : R x y) : False := by
    have nx : x ≠ e := by rintro rfl; exact free _ hy h
    have ny : y ≠ e := by rintro rfl; exact free _ hx (hs _ _ h)
    exact proper x y nx ny h ((hx.resolve_left nx).2.trans (hy.resolve_left ny).2.symm)
  have diff (x : W) : (f (c x)).val ≠ b := (mem_erase.mp (f (c x)).property).1
  apply bad
  refine ⟨fun x => if pick x then b else (f (c x)).val,?_,?_⟩
  · intro x y h
    by_cases hx : pick x
    · have hy : ¬pick y := fun a => independent x y hx a h
      simpa only [if_pos hx,if_neg hy] using (diff y).symm
    by_cases hy : pick y
    · simpa only [if_neg hx,if_pos hy] using diff x
    simp only [if_neg hx,if_neg hy]
    exact fun eq => proper x y (fun e => hx (.inl e)) (fun e => hy (.inl e)) h
      (f.injective (Subtype.ext eq))
  · intro x
    change (if pick x then b else (f (c x)).val) ∈ L x
    by_cases hx : pick x
    · rw [if_pos hx]
      have eq : L x = L e := hx.elim (fun h => congrArg L h) And.left
      rw [eq,he]
      exact mem_erase.mpr ⟨ne.symm,hb⟩
    rw [if_neg hx]
    rcases either x with left|right
    · rw [left]
      refine mem_erase.mpr ⟨?_,(mem_erase.mp (f (c x)).property).2⟩
      intro h
      exact hx (.inr ⟨left.trans he.symm,f.injective (Subtype.ext (h.trans key.symm))⟩)
    · rw [right]
      exact (f (c x)).property

lemma pack (R : W → W → Prop) (P : Finset ℕ) (hp : P.card = D+1)
    (a b : ℕ) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (L : W → Finset ℕ) (S : Finset W)
    (left : ∀ x ∈ S, L x = P.erase a) (right : ∀ x ∉ S, L x = P.erase b)
    (A B : Finset W) (hA : A ⊆ S) (hB : ∀ x ∈ B, x ∉ S)
    (ma : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y) (mb : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (c : W → Fin (D-1)) (ok : ∀ x ∉ A ∪ B, ∀ y ∉ A ∪ B, R x y → c x ≠ c y) :
    ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x := by
  let Q := (P.erase a).erase b
  let E : Fin (D-1) ≃ Q := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]
    unfold Q
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,hp]
    omega)
  let z := fun x => if x ∈ A then b else if x ∈ B then a else (E (c x)).val
  have za (x) (hx : x ∉ A) : z x ≠ b := by
    unfold z
    rw [if_neg hx]
    split
    · exact ne
    · exact (mem_erase.mp (E (c x)).property).1
  have zb (x) (hx : x ∉ B) : z x ≠ a := by
    unfold z
    rw [if_neg hx]
    split
    · exact ne.symm
    · exact (mem_erase.mp (mem_erase.mp (E (c x)).property).2).1
  have h1 (x) (hx : x ∈ A) : z x = b := if_pos hx
  have h2 (x) (hx : x ∈ B) : z x = a := by
    have v : x ∉ A := fun a => hB x hx (hA a)
    simp [z,v,hx]
  refine ⟨z,?_,?_⟩
  · intro x y r eq
    by_cases ax : x ∈ A
    · have ay : y ∈ A := Classical.byContradiction fun h => za y h (eq.symm.trans (h1 x ax))
      exact ma x ax y ay r
    by_cases ay : y ∈ A
    · exact za x ax (eq.trans (h1 y ay))
    by_cases bx : x ∈ B
    · have by' : y ∈ B := Classical.byContradiction fun h => zb y h (eq.symm.trans (h2 x bx))
      exact mb x bx y by' r
    by_cases by' : y ∈ B
    · exact zb x bx (eq.trans (h2 y by'))
    simp only [z,if_neg ax,if_neg ay,if_neg bx,if_neg by'] at eq
    exact ok x (by simp [ax,bx]) y (by simp [ay,by']) r (E.injective (Subtype.ext eq))
  · intro x
    have hz : z x ∈ P := by
      unfold z
      split
      · exact hb
      split
      · exact ha
      · exact (mem_erase.mp (mem_erase.mp (E (c x)).property).2).2
    by_cases hx : x ∈ S
    · rw [left x hx]
      exact mem_erase.mpr ⟨zb x fun a => hB x a hx,hz⟩
    · rw [right x hx]
      exact mem_erase.mpr ⟨za x fun a => hx (hA a),hz⟩

lemma both (R : W → W → Prop) (hs : ∀ x y, R x y → R y x)
    (hi : ∀ x, ¬ R x x) (P : Finset ℕ) (hp : P.card = D+1)
    (a b : ℕ) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (L : W → Finset ℕ) (S : Finset W)
    (left : ∀ x ∈ S, L x = P.erase a) (right : ∀ x ∉ S, L x = P.erase b)
    (bad : ¬ ∃ z : W → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x)
    (e : W) (c : W → Fin D) (proper : ∀ x y, x ≠ e → y ≠ e → R x y → c x ≠ c y) (i : Fin D) :
    ∃ x, R e x ∧ (x ∈ S ↔ e ∈ S) ∧ c x = i := by
  have either (x) : L x = P.erase a ∨ L x = P.erase b := by
    by_cases hx : x ∈ S
    · exact .inl (left x hx)
    · exact .inr (right x hx)
  have key (x) : b ∈ L x ↔ x ∈ S := by
    by_cases h : x ∈ S
    · rw [left x h]
      exact iff_of_true (mem_erase.mpr ⟨ne.symm,hb⟩) h
    · simp [right x h,h]
  have f : ∃ x, R e x ∧ L x = L e ∧ c x = i := by
    rcases either e with l | r
    · exact forced R hs hi P hp a b ha hb ne L either bad e l c proper i
    · exact forced R hs hi P hp b a hb ha ne.symm L (fun x => (either x).symm) bad e r c proper i
  obtain ⟨x,h,m,t⟩ := f
  exact ⟨x,h,by rw [← key,← key,m],t⟩

end Binary

lemma replaceMatching {W : Type} [DecidableEq W] (R : W → W → Prop)
    (M : W → Finset ℕ) (b : ℕ) (S : Finset W) (allowed : ∀ x ∈ S, b ∈ M x)
    (A : Finset W) (sub : A ⊆ S) (ma : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (z : W → ℕ) (hz : ∀ x ∉ A, ∀ y ∉ A, R x y → z x ≠ z y)
    (ok : ∀ x ∉ A, z x ∈ (M x).erase b) :
    ∃ c : W → ℕ, (∀ x y, R x y → c x ≠ c y) ∧ ∀ x, c x ∈ M x := by
  refine ⟨fun x => if x ∈ A then b else z x,?_,?_⟩
  · intro x y h
    by_cases hx : x ∈ A
    · have hy : y ∉ A := fun p => ma x hx y p h
      simpa only [if_pos hx,if_neg hy] using (mem_erase.mp (ok y hy)).1.symm
    by_cases hy : y ∈ A
    · simpa only [if_neg hx,if_pos hy] using (mem_erase.mp (ok x hx)).1
    simpa only [if_neg hx,if_neg hy] using hz x hx y hy h
  · intro x
    by_cases hx : x ∈ A
    · simpa only [if_pos hx] using allowed x (sub hx)
    · simpa only [if_neg hx] using (mem_erase.mp (ok x hx)).2

/-- Choose b missing at an actual edge, so an ordinary-list edge remains
after minimization. The surviving exceptional lists are either all equal,
giving the partition for H1, or contain two distinct values, giving H2. -/
theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1.H1 := by
  intro binary mixed V _ _ G _ no del L size many hp pair
  let P := univ.biUnion (fun e : G.edgeSet => L e.val)
  change P.card < G.edgeFinset.card at many
  change P.card = G.maxDegree + 1 at hp
  let R := fun x y : G.edgeSet => x ≠ y ∧ ∃ u v w : V, x.val = s(u,v) ∧ y.val = s(u,w)
  have hs : ∀ x y, R x y → R y x := by
    rintro x y ⟨ne,u,v,w,hx,hy⟩
    exact ⟨ne.symm,u,w,v,hy,hx⟩
  have sub (x : G.edgeSet) : L x.val ⊆ P :=
    fun _ h => mem_biUnion.mpr ⟨x,mem_univ _,h⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨u,v,w,h1,h2,ne,_,_⟩ := pair t ht
  have hd : 2 ≤ G.maxDegree := by
    apply le_trans _ (G.degree_le_maxDegree u)
    rw [← G.card_neighborFinset_eq_degree]
    exact one_lt_card.mpr ⟨v,(G.mem_neighborFinset u v).mpr h1,
      w,(G.mem_neighborFinset u w).mpr h2,ne⟩
  let q : G.edgeSet := ⟨s(u,v),h1⟩
  obtain ⟨b,hb,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (L q.val).card < P.card by rw [size _ q.property,hp]; omega)
  obtain ⟨x,_,xb⟩ := mem_biUnion.mp hb
  by_contra bad
  have fail : ¬∃ z : G.edgeSet → ℕ, (∀ x y, R x y → z x ≠ z y) ∧ ∀ x, z x ∈ L x.val := by
    rintro ⟨z,hz,ok⟩
    exact bad (Repair.on_edges G R (fun _ _ => Iff.rfl) L z hz ok)
  obtain ⟨S,can,large,hsub,how,stop,smaller,freq,locks⟩ :=
    Repair.thin G hd P hp (fun x => L x.val) sub (fun x => size _ x.property)
      del many b hb ⟨x,xb⟩ fail
  let M := fun e : G.edgeSet => if e ∈ S then L e.val else P.erase b
  have outside : q ∉ S := fun h => miss (can q h)
  have right (y) (hy : y ∉ S) : M y = P.erase b := if_neg hy
  have onS (y) (hy : y ∈ S) : b ∈ M y := by
    simpa only [M,if_pos hy] using can y hy
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < S.card by omega)
  have support (a : ℕ) (ha : a ∈ P) :
      2 * G.maxDegree ≤ (univ.filter fun y => a ∈ M y).card + 2 := by
    have present : ∃ y, a ∈ M y := by
      by_cases ab : a = b
      · exact ⟨e,ab.symm ▸ onS e he⟩
      · exact ⟨q,by rw [right q outside]; exact mem_erase.mpr ⟨ab,ha⟩⟩
    by_contra! low
    exact stop (Repair.hall_rare G P hp M hsub how del many a present low)
  by_cases split : ∃ x ∈ S, ∃ y ∈ S, M x ≠ M y
  · obtain ⟨A,sa,_,ma,z,hz,ok⟩ := mixed V G no del hd P b S M hp many hb
      ⟨q,outside⟩ onS right hsub how split large support smaller freq locks
    exact stop (replaceMatching R M b S onS A sa ma z hz ok)
  obtain ⟨a,ha,missA⟩ := exists_mem_notMem_of_card_lt_card
    (show (M e).card < P.card by rw [show (M e).card = G.maxDegree from how e,hp]; omega)
  have diff : a ≠ b := fun h => missA (h.symm ▸ onS e he)
  have left (y) (hy : y ∈ S) : M y = P.erase a := by
    have same : M y = M e := Classical.byContradiction fun n => split ⟨y,hy,e,he,n⟩
    exact same.trans (ListWitness.list_eq hp (hsub e) (how e) ha missA)
  have other := support a ha
  have comp : (univ.filter fun y => a ∈ M y) = univ \ S := by
    ext y
    by_cases h : y ∈ S
    · simp [left y h,h]
    · simp [right y h,h,diff,ha]
  rw [comp] at other
  have pressure (p : G.edgeSet) (c : Sym2 V → Fin G.maxDegree)
      (hc : IsProperEdgeColoring (G.deleteEdges {p.val}) c) (i : Fin G.maxDegree) :
      ∃ y, R p y ∧ (y ∈ S ↔ p ∈ S) ∧ c y.val = i :=
    Binary.both R hs (fun _ h => h.1 rfl) P hp a b ha hb diff M S left right stop
      p (fun y => c y.val) (Repair.delete_proper G R (fun _ _ => Iff.rfl) p c hc) i
  obtain ⟨A,B,sa,sb,ma,mb,c,hc⟩ := binary V G no del hd (hp ▸ many) S large other pressure
  exact stop (Binary.pack R P hp a b ha hb diff M S left right A B sa sb ma mb c hc)

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R3
