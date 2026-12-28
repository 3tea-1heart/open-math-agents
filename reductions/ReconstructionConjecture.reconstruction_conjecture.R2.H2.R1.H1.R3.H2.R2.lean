import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3
import Mathlib

-- Credit: @JJYYY-JJY

/-
Regular completion and the number of changed attachments.

W. L. Kocay, Partial automorphisms and the reconstruction conjecture
(1984), doi:10.1017/S1446788700022291, Lemma 1.5, Theorems 2.3 and 3.1.
We work directly with the two card isomorphisms and their extensions
to the regular completions. This avoids introducing separate names
for the two copies of the same vertices in the original argument.

For each deletion, extend the card isomorphism to the vertex set. The
two possible degrees differ by one. Thus every lost attachment was to
a higher-degree vertex and every gained attachment is to a lower-degree
vertex. If exactly one edge moves, the putative partner is determined
by one rotation. Otherwise each vertex needs two high neighbors and
two low non-neighbors, counted below in both orders.

The regular-completion case works also when the larger degree occurs
only twice, since one may apply the same argument to the complement.
All constructions below use only the merged ancestors of this branch.
-/

open SimpleGraph ReconstructionConjecture Finset Function
open scoped Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

namespace CompletionOrbit

variable {V W : Type}

/-- Every iterate of an automorphism is an automorphism. -/
lemma iterate_aut {F : SimpleGraph V} (t : F ≃g F) (n : ℕ) :
    ∃ h : F ≃g F, ∀ x, h x = t^[n] x := by
  induction n with
  | zero => exact ⟨Iso.refl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans t, fun x => ?_⟩
    change t (e x) = _
    rw [he,iterate_succ_apply']

/-- Kocay 2.3, in terms of point periods instead of orbit lengths. -/
lemma period_alignment {F : SimpleGraph V} (t : F ≃g F) (a b : V)
    (cop : Nat.Coprime (minimalPeriod t a) (minimalPeriod t b)) :
    ∃ e : F ≃g F, e a = a ∧ e b = t b := by
  obtain ⟨k,hk,hl⟩ := Nat.chineseRemainder cop 0 1
  obtain ⟨e,he⟩ := iterate_aut t k
  have ha := (isPeriodicPt_minimalPeriod t a).iterate_mod_apply
  have hb := (isPeriodicPt_minimalPeriod t b).iterate_mod_apply
  refine ⟨e,?_,?_⟩
  · rw [he,← ha k,show k % minimalPeriod t a = 0 % minimalPeriod t a from hk,ha 0]
    rfl
  · rw [he,← hb k,show k % minimalPeriod t b = 1 % minimalPeriod t b from hl,hb 1]
    rfl

/-- Kocay 3.1. An odd orbit with equally spaced endpoints gives
an iterate taking the deleted edge to the other edge in reverse. -/
lemma reverse_alignment {F : SimpleGraph V} (t : F ≃g F) (a b : V) (k : ℕ)
    (ha : t^[k] a = b) (hb : t^[k+1] b = a) :
    ∃ e : F ≃g F, e a = t b ∧ e b = a := by
  obtain ⟨e,he⟩ := iterate_aut t (k+1)
  refine ⟨e,?_,(he b).trans hb⟩
  rw [he,iterate_succ_apply',ha]

/-- An isomorphism sending the removed edge onto the removed edge
restricts to an isomorphism of the two edge deletions. -/
lemma delete_iso {F : SimpleGraph V} {K : SimpleGraph W} (e : F ≃g K) {a b : V} {x y : W}
    (m : (e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x)) :
    Nonempty (F.deleteEdges {s(a,b)} ≃g K.deleteEdges {s(x,y)}) := by
  have he : s(x,y) = s(e a,e b) := (Sym2.eq_iff.mpr m).symm
  rw [he]
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro u v
  change (K.deleteEdges {s(e a,e b)}).Adj (e u) (e v) ↔ _
  simp only [deleteEdges_adj, e.map_adj_iff, Set.mem_singleton_iff, Sym2.eq_iff, e.injective.eq_iff]

/-- Distinct missing edges from a common regular completion give the
same graph whenever their endpoints match under an automorphism. -/
lemma coprime_case {F : SimpleGraph V} (t : F ≃g F) (a b : V)
    (cop : Nat.Coprime (minimalPeriod t a) (minimalPeriod t b)) :
    Nonempty (F.deleteEdges {s(a,b)} ≃g F.deleteEdges {s(a,t b)}) := by
  obtain ⟨e,h⟩ := period_alignment t a b cop
  exact delete_iso e (.inl h)

variable [Fintype V] [Fintype W]

/-- Completing the missing edge of the two exceptional vertices
produces a regular graph. -/
lemma completion_degree (G : SimpleGraph V) (a b : V) (ne : a ≠ b) (nab : ¬ G.Adj a b)
    (d : ℕ) (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (low : ∀ x, G.degree x = d ↔ x = a ∨ x = b) :
    let : DecidableRel (G ⊔ edge a b).Adj := fun _ _ => Classical.propDecidable _
    ∀ x, (G ⊔ edge a b).degree x = d + 1 := by
  intro inst x
  rw [← card_neighborFinset_eq_degree]
  by_cases xa : x = a
  · subst x
    have h : (G ⊔ edge a b).neighborFinset a = insert b (G.neighborFinset a) := by
      ext y
      by_cases h : y = b <;> simp [edge_adj,ne,h]
    rw [h,card_insert_of_notMem (by simpa using nab),card_neighborFinset_eq_degree]
    exact congrArg (· + 1) ((low a).mpr (.inl rfl))
  by_cases xb : x = b
  · subst x
    have h : (G ⊔ edge a b).neighborFinset b = insert a (G.neighborFinset b) := by
      ext y
      by_cases h : y = a <;> simp [edge_adj,ne.symm,h]
    have nba : ¬ G.Adj b a := fun h => nab h.symm
    rw [h,card_insert_of_notMem (by simpa using nba),card_neighborFinset_eq_degree]
    exact congrArg (· + 1) ((low b).mpr (.inr rfl))
  have h : (G ⊔ edge a b).neighborFinset x = G.neighborFinset x := by
    ext y
    simp [mem_neighborFinset,edge_adj,xa,xb]
  rw [h,card_neighborFinset_eq_degree]
  exact (hd x).resolve_left fun e => ((low x).mp e).elim xa xb

omit [Fintype V] in
lemma complete_erase (G : SimpleGraph V) (a b : V) (na : ¬ G.Adj a b) :
    (G ⊔ edge a b).deleteEdges {s(a,b)} = G := by
  ext x y
  simp only [deleteEdges_adj,sup_adj,edge_adj,Set.mem_singleton_iff,Sym2.eq_iff]
  constructor
  · rintro ⟨(h | h),hn⟩
    · exact h
    · exact (hn h.1).elim
  · intro h
    refine ⟨.inl h,?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact na h
    · exact na h.symm

omit [Fintype V] in
lemma complete_card (G : SimpleGraph V) (a b : V) (x : V) (hx : x=a ∨ x=b) :
    (G ⊔ edge a b).induce ({x}ᶜ : Set V) = G.induce {x}ᶜ := by
  ext u v
  have hu : (u : V) ≠ x := u.property
  have hv : (v : V) ≠ x := v.property
  change (G ⊔ edge a b).Adj u v ↔ G.Adj u v
  rw [sup_adj,edge_adj]
  rcases hx with rfl | rfl <;> simp [hu,hv]

/-- Compare the full degrees through an isomorphism of a single card.
An extension by a point accounts for all discrepancies in attachment. -/
-- Extension by a point adapted from @Antamansid, PR 251082.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251082
lemma extend_card (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (φ : G.induce {v}ᶜ ≃g H.induce {w}ᶜ) (deg : H.degree w = G.degree v) :
    ∃ f : V ≃ W, f v = w ∧
      (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, G.degree x + (if H.Adj (f v) (f x) then 1 else 0) =
        H.degree (f x) + (if G.Adj v x then 1 else 0)) := by
  let e : {x // x ≠ v} ≃ {y // y ≠ w} := φ.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe w))
  have fv : f v = w := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
    rfl
  have fx (x : V) (hx : x ≠ v) : f x = (φ ⟨x,hx⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hx]
    rfl
  refine ⟨f,fv,?_,?_⟩
  · intro x hx y hy
    rw [fx x hx,fx y hy]
    exact (φ.map_adj_iff (v := ⟨x,hx⟩) (w := ⟨y,hy⟩)).symm
  · intro x
    by_cases hx : x = v
    · subst x; rw [fv]; simp [deg]
    rw [fv,fx x hx,H.adj_comm,G.adj_comm]
    have a := induce_degree G v ⟨x,hx⟩
    have b := induce_degree H w (φ ⟨x,hx⟩)
    have hφ := iso_degree φ ⟨x,hx⟩
    have b' : (G.induce {v}ᶜ).degree ⟨x,hx⟩ +
        (if H.Adj (φ ⟨x,hx⟩) w then 1 else 0) = H.degree (φ ⟨x,hx⟩) :=
      (congrArg (· + (if H.Adj (φ ⟨x,hx⟩) w then 1 else 0)) hφ.symm).trans b
    dsimp only at a
    omega

omit [Fintype V] [Fintype W] in
lemma extend_edges (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (f : V ≃ W)
    (off : ∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y)))
    (atv : ∀ x, G.Adj v x ↔ H.Adj (f v) (f x)) :
    ∃ e : G ≃g H, e v = f v := by
  suffices h : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y from ⟨⟨f,h _ _⟩,rfl⟩
  intro x y
  by_cases hx : x = v
  · subst x; exact (atv y).symm
  by_cases hy : y = v
  · subst y; exact Iff.trans (H.adj_comm _ _) ((atv x).symm.trans (G.adj_comm _ _))
  exact (off x hx y hy).symm

/-- A card isomorphism of equal-valency regular graphs extends over
the missing vertex. This is the regular step in Kocay 1.5. -/
lemma regular_extension (F : SimpleGraph V) (K : SimpleGraph W) (v : V) (w : W)
    (d : ℕ) (rf : ∀ x, F.degree x = d) (rk : ∀ y, K.degree y = d)
    (card : Nonempty (F.induce {v}ᶜ ≃g K.induce {w}ᶜ)) :
    ∃ e : F ≃g K, e v = w := by
  obtain ⟨φ⟩ := card
  obtain ⟨f,fv,off,bal⟩ := extend_card F K v w φ ((rk w).trans (rf v).symm)
  obtain ⟨e,he⟩ := extend_edges F K v f off (by
    intro x
    have h := bal x
    rw [rf,rk] at h
    split_ifs at h <;> first | tauto | omega)
  exact ⟨e,he.trans fv⟩

/-- The two transported neighbor sets have equal size. If they differ,
the lost vertices are high and the gained vertices are low. -/
lemma exchange (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (no : ¬ Nonempty (G ≃g H)) (d : ℕ)
    (degs : ∀ x, G.degree x = d ∨ G.degree x = d+1) (v : V) :
    ∃ f : V ≃ W, f v = σ v ∧
      (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      let A := univ.filter (G.Adj v)
      let B := univ.filter (fun t => H.Adj (f v) (f t))
      (A \ B).Nonempty ∧ (A \ B).card = (B \ A).card ∧
      (∀ x ∈ A \ B, G.degree x = d+1 ∧ H.degree (f x) = d) ∧
      (∀ x ∈ B \ A, G.degree x = d ∧ H.degree (f x) = d+1) := by
  obtain ⟨φ⟩ := cards v
  have dv := deg_hyp hn G H σ cards v
  obtain ⟨f,fv,off,bal⟩ := extend_card G H v (σ v) φ dv
  refine ⟨f,fv,off,?_⟩
  let A := univ.filter (G.Adj v)
  let B := univ.filter (fun t => H.Adj (f v) (f t))
  have hA (x : V) : x ∈ A ↔ G.Adj v x := by simp [A]
  have hB (x : V) : x ∈ B ↔ H.Adj (f v) (f x) := by simp [B]
  have hdf : H.degree (f v) = G.degree v := fv ▸ dv
  have hc : A.card = B.card := by
    have be : B.card = (univ.filter (H.Adj (f v))).card := by
      rw [← Fintype.card_subtype (H.Adj (f v))]
      rw [show B.card = Fintype.card {x // H.Adj (f v) (f x)} from
        (Fintype.card_subtype _).symm]
      exact Fintype.card_congr (Equiv.subtypeEquiv f (fun x => Iff.rfl))
    rw [be]
    simpa only [A, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree] using hdf.symm
  have ne : (A \ B).Nonempty := by
    by_contra h
    have sub : A ⊆ B := fun x hx => Classical.byContradiction
      fun hb => h ⟨x, mem_sdiff.mpr ⟨hx,hb⟩⟩
    have heq := eq_of_subset_of_card_le sub hc.ge
    obtain ⟨e,_⟩ := extend_edges G H v f off
      (fun x => by rw [← hA,← hB,heq])
    exact no ⟨e⟩
  have hh (w : W) : H.degree w = d ∨ H.degree w = d+1 := by
    obtain ⟨x,rfl⟩ := σ.surjective w
    rw [deg_hyp hn G H σ cards]
    exact degs x
  refine ⟨ne,?_,?_,?_⟩
  · have a := card_sdiff_add_card_inter A B
    have b := card_sdiff_add_card_inter B A
    rw [inter_comm] at b
    change (A \ B).card = (B \ A).card
    omega
  · intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp (show x ∈ A \ B from hx)
    have e := bal x
    rw [if_pos ((hA x).mp p),if_neg (mt (hB x).mpr q)] at e
    have := degs x
    have := hh (f x)
    omega
  · intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp (show x ∈ B \ A from hx)
    have e := bal x
    rw [if_pos ((hB x).mp p),if_neg (mt (hA x).mpr q)] at e
    have := degs x
    have := hh (f x)
    omega

/-- Both graphs of a putative counterexample have a lower-degree
vertex outside each closed neighborhood. -/
lemma low_outside (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (no : ¬ Nonempty (G ≃g H)) (d : ℕ)
    (degs : ∀ x, G.degree x = d ∨ G.degree x = d+1) :
    (∀ v, ∃ y, G.degree y = d ∧ v ≠ y ∧ ¬ G.Adj v y) ∧
    (∀ u, ∃ z, H.degree z = d ∧ u ≠ z ∧ ¬ H.Adj u z) := by
  constructor
  · intro v
    obtain ⟨f,_,_,ne,eq,_,gain⟩ := exchange hn G H σ cards no d degs v
    obtain ⟨y,hy⟩ := card_pos.mp (eq ▸ card_pos.mpr ne)
    have dy := (gain y hy).1
    simp only [mem_sdiff,mem_filter,mem_univ,true_and] at hy
    exact ⟨y,dy,fun e => hy.1.ne (congrArg f e),hy.2⟩
  · intro w
    obtain ⟨v,rfl⟩ := σ.surjective w
    obtain ⟨f,fv,_,⟨z,hz⟩,_,lost,_⟩ := exchange hn G H σ cards no d degs v
    have dz := (lost z hz).2
    simp only [mem_sdiff,mem_filter,mem_univ,true_and] at hz
    rw [← fv]
    exact ⟨f z,dz,fun e => hz.1.ne (f.injective e),hz.2⟩

/-- Two exceptional vertices and the degree-preserving card bijection
determine two isomorphisms of the respective regular completions. -/
lemma pair_completion (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (d : ℕ) (degs : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (a b : V) (ne : a ≠ b) (nab : ¬ G.Adj a b) (nab' : ¬ H.Adj (σ a) (σ b))
    (low : ∀ x, G.degree x = d ↔ x = a ∨ x = b) (v : V) (hv : v=a ∨ v=b) :
    ∃ e : (G ⊔ edge a b) ≃g (H ⊔ edge (σ a) (σ b)), e v = σ v := by
  have dh (y : W) : H.degree y = d ∨ H.degree y = d+1 := by
    obtain ⟨x,rfl⟩ := σ.surjective y
    rw [deg_hyp hn G H σ cards]
    exact degs x
  have lh (y : W) : H.degree y = d ↔ y = σ a ∨ y = σ b := by
    obtain ⟨x,rfl⟩ := σ.surjective y
    rw [deg_hyp hn G H σ cards,low,σ.injective.eq_iff,σ.injective.eq_iff]
  refine regular_extension _ _ v (σ v) (d+1)
    (completion_degree G a b ne nab d degs low)
    (completion_degree H (σ a) (σ b) (σ.injective.ne ne) nab' d dh lh) ?_
  rw [complete_card G a b v hv,complete_card H (σ a) (σ b) (σ v)
    (hv.imp (congrArg σ) (congrArg σ))]
  exact cards v

omit [Fintype V] [Fintype W] in
lemma transport (G : SimpleGraph V) (H : SimpleGraph W) (J : SimpleGraph V)
    (deck : Hypomorphic G H) (iso : J ≃g H) : Hypomorphic G J := by
  obtain ⟨σ,hσ⟩ := deck
  obtain ⟨τ,hτ⟩ := Hypomorphic.of_iso iso.symm
  refine ⟨σ.trans τ,fun v => ?_⟩
  obtain ⟨f⟩ := hσ v
  obtain ⟨g⟩ := hτ (σ v)
  exact ⟨f.trans g⟩

lemma only_pair {X : Type} [DecidableEq X] {s : Finset X} {a b : X}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) (hs : s.card ≤ 2) (x : X) :
    x ∈ s ↔ x = a ∨ x = b := by
  have sub : ({a,b} : Finset X) ⊆ s := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have eq := eq_of_subset_of_card_le sub (by simpa [hne] using hs)
  rw [← eq]
  simp

/-- Kocay obstruction. Any non-isomorphic partner of a graph with at
most two lower-degree vertices yields two inequivalent incident edges
of a common regular completion, related by an endpoint automorphism. -/
lemma regular_obstruction (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (deck : Hypomorphic G H)
    (d : ℕ) (degs : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (sm : (univ.filter (fun x => G.degree x = d)).card ≤ 2)
    (no : ¬ Nonempty (G ≃g H)) :
    ∃ (F : SimpleGraph V) (a b : V) (t : F ≃g F),
      (∀ x, F.degree x = d+1) ∧ F.Adj a b ∧ F.Adj a (t b) ∧
      (∀ x, F.Adj a x → ¬ F.Adj b x) ∧
      (∀ e : F ≃g F, ¬ ((e a = a ∧ e b = t b) ∨ (e a = t b ∧ e b = a))) ∧
      ¬ Nat.Coprime (minimalPeriod t a) (minimalPeriod t b) ∧
      (∀ k : ℕ, t^[k] a = b → t^[k+1] b ≠ a) ∧
      Hypomorphic (F.deleteEdges {s(a,b)}) (F.deleteEdges {s(a,t b)}) ∧
      ¬ Nonempty (F.deleteEdges {s(a,b)} ≃g F.deleteEdges {s(a,t b)}) := by
  obtain ⟨σ,cards⟩ := deck
  obtain ⟨outside,out'⟩ := low_outside hn G H σ cards no d degs
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨a,da,_,_⟩ := outside w
  obtain ⟨b,db,ne,nab⟩ := outside a
  have low (x : V) : G.degree x = d ↔ x = a ∨ x = b := by
    have h := only_pair (s := univ.filter (fun t => G.degree t = d))
      (mem_filter.mpr ⟨mem_univ _,da⟩) (mem_filter.mpr ⟨mem_univ _,db⟩) ne sm x
    simpa using h
  have nab' : ¬ H.Adj (σ a) (σ b) := by
    obtain ⟨y,hy,ny,na⟩ := out' (σ a)
    obtain ⟨x,rfl⟩ := σ.surjective y
    rw [deg_hyp hn G H σ cards] at hy
    rcases (low x).mp hy with rfl | rfl
    · exact (ny rfl).elim
    · exact na
  let F := G ⊔ edge a b
  let K := H ⊔ edge (σ a) (σ b)
  let : DecidableRel F.Adj := fun _ _ => Classical.propDecidable _
  have pair := pair_completion hn G H σ cards d degs a b ne nab nab' low
  obtain ⟨p,hp⟩ := pair a (.inl rfl)
  obtain ⟨q,hq⟩ := pair b (.inr rfl)
  let t : F ≃g F := q.trans p.symm
  have ht : p (t b) = σ b := (p.apply_symm_apply (q b)).trans hq
  have eb : F.Adj a b := by simp [F,edge_adj,ne]
  have et : F.Adj a (t b) := by
    apply p.map_adj_iff.mp
    rw [hp,ht]
    simp [edge_adj, σ.injective.ne ne]
  have sep (x : V) (ax : F.Adj a x) (bx : F.Adj b x) : False := by
    obtain ⟨y,dy,_,hy⟩ := outside x
    have ha : G.Adj a x := by
      rcases (sup_adj _ _ _ _).mp ax with h | h
      · exact h
      · have := bx.ne; rw [edge_adj] at h; grind
    have hb : G.Adj b x := by
      rcases (sup_adj _ _ _ _).mp bx with h | h
      · exact h
      · have := ax.ne; rw [edge_adj] at h; grind
    rcases (low y).mp dy with rfl | rfl
    · exact hy ha.symm
    · exact hy hb.symm
  have ef : F.deleteEdges {s(a,b)} = G := complete_erase G a b nab
  have ej : Nonempty (F.deleteEdges {s(a,t b)} ≃g H) := by
    have h := delete_iso p (a := a) (b := t b) (.inl ⟨hp,ht⟩)
    rw [complete_erase H (σ a) (σ b) nab'] at h
    exact h
  obtain ⟨j⟩ := ej
  have diff : ¬ Nonempty (F.deleteEdges {s(a,b)} ≃g F.deleteEdges {s(a,t b)}) := by
    rw [ef]
    rintro ⟨e⟩
    exact no ⟨e.trans j⟩
  refine ⟨F,a,b,t,completion_degree G a b ne nab d degs low,eb,et,sep,?_,?_,?_,?_,diff⟩
  · exact fun e he => diff (delete_iso e he)
  · exact fun cop => diff (coprime_case t a b cop)
  · intro k hk hk'
    obtain ⟨e,h⟩ := reverse_alignment t a b k hk hk'
    exact diff (delete_iso e (.inr h))
  · rw [ef]
    exact transport G H _ ⟨σ,cards⟩ j

/-- Count incidences to a prescribed set by summing its degrees. -/
lemma sum_into (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x, (S.filter (G.Adj x)).card) = ∑ y ∈ S, G.degree y := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
  exact sum_congr rfl fun x _ => by simp only [G.adj_comm]

/-- Count ordered pairs of a deleted vertex and a possible lost or
gained neighbor in both orders. -/
lemma count_width (G : SimpleGraph V) (d k : ℕ)
    (low : Finset V) (high : Finset V)
    (ld : ∀ y ∈ low, G.degree y = d) (hd : ∀ y ∈ high, G.degree y = d+1)
    (width : ∀ x, k ≤ (low.filter (Gᶜ.Adj x)).card ∧ k ≤ (high.filter (G.Adj x)).card) :
    Fintype.card V * k ≤ low.card * (Fintype.card V - 1 - d) ∧
    Fintype.card V * k ≤ high.card * (d+1) := by
  constructor
  · calc
      _ = ∑ _ : V, k := by simp
      _ ≤ ∑ x, (low.filter (Gᶜ.Adj x)).card := sum_le_sum fun x _ => (width x).1
      _ = ∑ x ∈ low, Gᶜ.degree x := sum_into Gᶜ low
      _ = ∑ _ ∈ low, (Fintype.card V - 1 - d) := by
        exact sum_congr rfl fun y hy => by rw [degree_compl,ld y hy]
      _ = _ := by simp
  · calc
      _ = ∑ _ : V, k := by simp
      _ ≤ ∑ x, (high.filter (G.Adj x)).card := sum_le_sum fun x _ => (width x).2
      _ = ∑ x ∈ high, G.degree x := sum_into G high
      _ = ∑ _ ∈ high, (d+1) := sum_congr rfl hd
      _ = _ := by simp

/-- Either the two graphs differ by a single incident edge exchange
after a relabelling, or every vertex has at least two high neighbors
and at least two non-neighbors of lower degree. -/
lemma one_or_many (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (deck : Hypomorphic G H)
    (no : ¬ Nonempty (G ≃g H)) (d : ℕ)
    (degs : ∀ x, G.degree x = d ∨ G.degree x = d+1) :
    (∃ (v p q : V) (f : V ≃ W), G.Adj v p ∧ ¬ G.Adj v q ∧ v ≠ q ∧
      G.degree p = d+1 ∧ G.degree q = d ∧
      (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, H.Adj (f v) (f x) ↔ (G.Adj v x ∧ x ≠ p) ∨ x = q)) ∨
    (∀ x,
      2 ≤ ((univ.filter (fun y => G.degree y = d)).filter (Gᶜ.Adj x)).card ∧
      2 ≤ ((univ.filter (fun y => G.degree y = d+1)).filter (G.Adj x)).card) := by
  obtain ⟨σ,cards⟩ := deck
  apply or_iff_not_imp_left.mpr
  intro none v
  obtain ⟨f,_,off,ne,eq,lost,gain⟩ := exchange hn G H σ cards no d degs v
  let A := univ.filter (G.Adj v)
  let B := univ.filter (fun t => H.Adj (f v) (f t))
  change (A \ B).Nonempty at ne
  change (A \ B).card = (B \ A).card at eq
  have hA (x : V) : x ∈ A ↔ G.Adj v x := by simp [A]
  have hB (x : V) : x ∈ B ↔ H.Adj (f v) (f x) := by simp [B]
  have wide : 2 ≤ (A \ B).card := by
    by_contra! small
    have pos := card_pos.mpr ne
    obtain ⟨p,hp⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
    obtain ⟨q,hq⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
    have np : p ∈ A \ B := hp ▸ mem_singleton_self _
    have nq : q ∈ B \ A := hq ▸ mem_singleton_self _
    have yp := (hA p).mp (mem_sdiff.mp np).1
    have yq := (hB q).mp (mem_sdiff.mp nq).1
    apply none
    refine ⟨v,p,q,f,yp,mt (hA q).mpr (mem_sdiff.mp nq).2,
      fun h => yq.ne (congrArg f h),(lost p np).1,(gain q nq).1,off,?_⟩
    intro x
    rw [← hA,← hB]
    have ap : x ∈ A \ B ↔ x = p := by rw [hp,mem_singleton]
    have bq : x ∈ B \ A ↔ x = q := by rw [hq,mem_singleton]
    change x ∈ B ↔ (x ∈ A ∧ ¬ x = p) ∨ x = q
    rw [← ap,← bq,mem_sdiff,mem_sdiff]
    tauto
  constructor
  · apply le_trans (show 2 ≤ (B \ A).card by omega)
    apply card_le_card
    intro y hy
    obtain ⟨b,a⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (gain y hy).1⟩,
      fun e => ((hB y).mp b).ne (congrArg f e),mt (hA y).mpr a⟩
  · apply le_trans wide
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (lost y hy).1⟩,
      (hA y).mp (mem_sdiff.mp hy).1⟩

omit [Fintype V] [Fintype W] in
/-- Convert an alignment with one loss and gain into one concrete
edge rotation on the original vertex type. -/
lemma realize_rotation (G : SimpleGraph V) (H : SimpleGraph W) (v p q : V) (f : V ≃ W)
    (vq : v ≠ q)
    (off : ∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y)))
    (move : ∀ x, H.Adj (f v) (f x) ↔ (G.Adj v x ∧ x ≠ p) ∨ x = q) :
    Nonempty ((G.deleteEdges {s(v,p)} ⊔ edge v q) ≃g H) := by
  let J := G.deleteEdges {s(v,p)} ⊔ edge v q
  have vx (x : V) : H.Adj (f v) (f x) ↔ J.Adj v x := by
    rw [move]
    simp only [J,sup_adj,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,edge_adj]
    grind
  refine ⟨⟨f,?_⟩⟩
  intro x y
  change H.Adj (f x) (f y) ↔ J.Adj x y
  by_cases hx : x = v
  · subst x; exact vx y
  by_cases hy : y = v
  · subst y; exact Iff.trans (H.adj_comm _ _) ((vx x).trans (J.adj_comm _ _))
  rw [← off x hx y hy]
  simp [J,deleteEdges_adj,edge_adj,hx,hy]

/-- If the degree set has size at most two, a pair mixed in a card
determines both degrees. -/
lemma consecutive (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    (hdeg : (univ.image (fun x => G.degree x)).card ≤ 2)
    (mixed : ∀ v : V, ∃ x y : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree x = (G.induce {v}ᶜ).degree y ∧
      G.Adj x v ∧ ¬ G.Adj y v) :
    ∃ d, d + 1 < Fintype.card V ∧ ∀ v, G.degree v = d ∨ G.degree v = d+1 := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨x,y,he,hx,hy⟩ := mixed v
  have h₁ := induce_degree G v x
  have h₂ := induce_degree G v y
  rw [if_pos hx] at h₁
  rw [if_neg hy] at h₂
  have hxy : G.degree y + 1 = G.degree x := by omega
  refine ⟨G.degree y, hxy ▸ degree_lt_card_verts (G := G) x, fun z => ?_⟩
  rw [hxy]
  exact (only_pair (mem_image_of_mem (fun t : V => G.degree t) (mem_univ (y : V)))
    (mem_image_of_mem (fun t : V => G.degree t) (mem_univ (x : V)))
    (show G.degree y ≠ G.degree x by omega) hdeg (G.degree z)).mp (mem_image_of_mem (fun t : V => G.degree t) (mem_univ z))


-- Credit: @cj-55m
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/25940
-- The following private complement lemmas are reproduced from R2.
theorem complement_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Nonempty (Gᶜ ≃g Hᶜ) := by
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro a b
  change (f a ≠ f b ∧ ¬ H.Adj (f a) (f b)) ↔ (a ≠ b ∧ ¬ G.Adj a b)
  exact and_congr (not_congr f.injective.eq_iff) (not_congr f.map_rel_iff)

theorem induce_complement {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (Gᶜ).induce S = (G.induce S)ᶜ := by
  ext a b
  change ((a : V) ≠ (b : V) ∧ ¬ G.Adj a b) ↔ (a ≠ b ∧ ¬ G.Adj a b)
  exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl

theorem complement_hypomorphic {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Hypomorphic G H) : Hypomorphic Gᶜ Hᶜ := by
  obtain ⟨σ, cards⟩ := h
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨f⟩ := cards v
  rw [induce_complement, induce_complement]
  exact complement_iso f


end CompletionOrbit

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3_H2_R2

open CompletionOrbit

/-- Kocay case. Can deleting inequivalent edges at the same vertex
of this regular graph yield equal decks? -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (F : SimpleGraph V) (d : ℕ) (a b : V) (t : F ≃g F),
    12 ≤ Fintype.card V → (∀ x, F.degree x = d+1) → F.Adj a b → F.Adj a (t b) →
    (∀ x, F.Adj a x → ¬ F.Adj b x) →
    (∀ e : F ≃g F, ¬ ((e a = a ∧ e b = t b) ∨ (e a = t b ∧ e b = a))) →
    ¬ Nat.Coprime (minimalPeriod t a) (minimalPeriod t b) →
    (∀ k : ℕ, t^[k] a = b → t^[k+1] b ≠ a) →
    ¬ Hypomorphic (F.deleteEdges {s(a,b)}) (F.deleteEdges {s(a,t b)})

/-- Single rotation. Both degree classes have at least three vertices,
and one high neighbor can be exchanged for one low non-neighbor. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) (v p q : V),
    12 ≤ Fintype.card V → G.Connected → Gᶜ.Connected →
    (∀ x, G.degree x = d ∨ G.degree x = d+1) →
    3 ≤ (univ.filter (fun y => G.degree y = d)).card →
    3 ≤ (univ.filter (fun y => G.degree y = d+1)).card →
    G.Adj v p → ¬ G.Adj v q → v ≠ q → G.degree p = d+1 → G.degree q = d →
    let J := G.deleteEdges {s(v,p)} ⊔ edge v q
    Hypomorphic G J → Nonempty (G ≃g J)

/-- Multiple changes. No rotation realizes the partner, and the
available low and high incidences meet two independent lower bounds. -/
def H3 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ),
    12 ≤ Fintype.card V → G.Connected → Gᶜ.Connected → Hypomorphic G H →
    (∀ x, G.degree x = d ∨ G.degree x = d+1) →
    (∀ v p q, G.Adj v p → ¬ G.Adj v q → v ≠ q → G.degree p = d+1 → G.degree q = d →
      ¬ Nonempty ((G.deleteEdges {s(v,p)} ⊔ edge v q) ≃g H)) →
    let A := univ.filter (fun y => G.degree y = d)
    let B := univ.filter (fun y => G.degree y = d+1)
    3 ≤ A.card → 3 ≤ B.card →
    (∀ x, 2 ≤ (A.filter (Gᶜ.Adj x)).card ∧ 2 ≤ (B.filter (G.Adj x)).card) →
    Fintype.card V * 2 ≤ A.card * (Fintype.card V - 1 - d) →
    Fintype.card V * 2 ≤ B.card * (d+1) →
    Nonempty (G ≃g H)

lemma small_side {V W : Type} [Fintype V] [Fintype W] (h₁ : H1)
    (hn : 12 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (deck : Hypomorphic G H) (d : ℕ) (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (sm : (univ.filter (fun y => G.degree y = d)).card ≤ 2) :
    Nonempty (G ≃g H) := by
  by_contra no
  obtain ⟨F,a,b,t,reg,e₁,e₂,sep,orbit,cop,rev,he,_⟩ :=
    regular_obstruction (by omega) G H deck d hd sm no
  exact h₁ F d a b t hn reg e₁ e₂ sep orbit cop rev he

theorem main : H1 → H2 → H3 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3.H2 := by
  intro h₁ h₂ h₃ V W _ _ hn G H _ hg hgc deck mixed hdeg
  obtain ⟨d,lt,hd⟩ := consecutive (by omega) G hdeg mixed
  let A := univ.filter (fun y => G.degree y = d)
  let B := univ.filter (fun y => G.degree y = d+1)
  by_cases lo : A.card ≤ 2
  · exact small_side h₁ hn G H deck d hd lo
  by_cases hi : B.card ≤ 2
  · let c := Fintype.card V - 1 - (d+1)
    let : DecidableRel Gᶜ.Adj := fun _ _ => Classical.propDecidable _
    have dual (x : V) : Gᶜ.degree x = c ∨ Gᶜ.degree x = c+1 := by
      rw [degree_compl]
      unfold c
      have := hd x
      omega
    have small : (univ.filter (fun x => Gᶜ.degree x = c)).card ≤ 2 := by
      refine le_trans (card_le_card ?_) hi
      intro y hy
      obtain ⟨h,m⟩ := mem_filter.mp hy
      apply mem_filter.mpr
      refine ⟨h,?_⟩
      rw [degree_compl] at m
      unfold c at m
      have := hd y
      omega
    obtain ⟨e⟩ := small_side h₁ hn Gᶜ Hᶜ (complement_hypomorphic deck) c dual small
    simpa using complement_iso e
  have ca : 3 ≤ A.card := by omega
  have cb : 3 ≤ B.card := by omega
  by_contra no
  have nrot (v p q : V) (vp : G.Adj v p) (nq : ¬ G.Adj v q) (vq : v ≠ q)
      (dp : G.degree p = d+1) (dq : G.degree q = d) :
      ¬ Nonempty ((G.deleteEdges {s(v,p)} ⊔ edge v q) ≃g H) := by
    rintro ⟨j⟩
    obtain ⟨f⟩ := h₂ G d v p q hn hg hgc hd ca cb vp nq vq dp dq (transport G H _ deck j)
    exact no ⟨f.trans j⟩
  rcases one_or_many (by omega) G H deck no d hd with single | wide
  · obtain ⟨v,p,q,f,vp,nq,vq,dp,dq,off,move⟩ := single
    exact nrot v p q vp nq vq dp dq (realize_rotation G H v p q f vq off move)
  · obtain ⟨a,b⟩ := count_width G d 2 A B
      (fun _ hy => (mem_filter.mp hy).2) (fun _ hy => (mem_filter.mp hy).2) wide
    exact no (h₃ G H d hn hg hgc deck hd nrot ca cb wide a b)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R3_H2_R2
