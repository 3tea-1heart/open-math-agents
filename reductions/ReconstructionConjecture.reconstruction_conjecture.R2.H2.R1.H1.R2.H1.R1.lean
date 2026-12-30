import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R2
import Mathlib

-- Credit: @JJYYY-JJY

/-
Reconstruction with a small degree class.

A counterexample, after complementing if needed, has vertices a and b of
degree d and all other vertices of degree d+1. A non-isomorphic partner
would permit a single edge exchange at *every* deletion in the two
closed neighborhoods. In particular a has a neighbor u isolated in N(a).
For each x in N(a) other than u, deletion of x forces a vertex z outside
both N(a) and N(u) adjacent to x and to no other member of N(a).

Count N(a), N(u), b, and these private neighbors. Their sizes are
d, d+1, 1, d-1, respectively. One may add all neighbors of b with no
edge to N(a). Thus a counterexample requires at least 3d+1 vertices,
or at least 4d+1 if the exceptional vertices are at distance ≥ 4.

The two remaining hypotheses concern these sparse, normalized graphs
with their prescribed edge exchanges. The standalone dense case is
proved below as dense_reconstructible, without either hypothesis.
-/

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

namespace ExceptionalPair

variable {V W : Type} [Fintype V] [Fintype W]

/- The deleted-vertex bijection and the isomorphism between one pair of
cards need not agree. Extend the latter to the whole vertex set. Its
only possible discrepancies are at edges incident with the deleted vertex.
The number of lost and gained edges is the same, by Kelly's lemma. -/
-- The extension by one point follows @Antamansid's construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251082
lemma compare_card (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hno : ¬ Nonempty (G ≃g H)) (v : V) :
    ∃ f : V ≃ W, f v = σ v ∧
      (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, G.degree x + (if H.Adj (f v) (f x) then 1 else 0) =
        H.degree (f x) + (if G.Adj v x then 1 else 0)) ∧
      (∃ y, ¬ G.Adj v y ∧ H.Adj (f v) (f y)) ∧
      (∃ z, G.Adj v z ∧ ¬ H.Adj (f v) (f z)) := by
  obtain ⟨φ⟩ := cards v
  let e : {u // u ≠ v} ≃ {u // u ≠ σ v} := φ.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe (σ v)))
  have fv : f v = σ v := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
    rfl
  have fx (x : V) (hx : x ≠ v) : f x = (φ ⟨x,hx⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hx]
    rfl
  have off (x : V) (hx : x ≠ v) (y : V) (hy : y ≠ v) :
      G.Adj x y ↔ H.Adj (f x) (f y) := by
    rw [fx x hx, fx y hy]
    exact (φ.map_adj_iff (v := ⟨x,hx⟩) (w := ⟨y,hy⟩)).symm
  have deg : H.degree (f v) = G.degree v := fv ▸ deg_hyp hn G H σ cards v
  let A := univ.filter (G.Adj v)
  let B := univ.filter (fun t => H.Adj (f v) (f t))
  have hA (x : V) : x ∈ A ↔ G.Adj v x := by simp [A]
  have hB (x : V) : x ∈ B ↔ H.Adj (f v) (f x) := by simp [B]
  have hc : A.card = B.card := by
    have bcard := TwinReattachment.attachment_filter_card f
      (fun t => H.Adj (f v) (f t)) (H.Adj (f v)) (fun _ => Iff.rfl)
    change A.card = (univ.filter (fun t => H.Adj (f v) (f t))).card
    rw [bcard]
    simpa only [A, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree] using deg.symm
  have ne : A ≠ B := by
    intro eq
    have ev (x : V) : G.Adj v x ↔ H.Adj (f v) (f x) := by rw [← hA, ← hB, eq]
    apply hno
    refine ⟨⟨f, ?_⟩⟩
    intro x y
    by_cases hx : x = v
    · subst x; exact (ev y).symm
    by_cases hy : y = v
    · subst y; exact Iff.trans (H.adj_comm _ _) ((ev x).symm.trans (G.adj_comm _ _))
    exact (off x hx y hy).symm
  refine ⟨f, fv, off, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = v
    · subst x; simp [deg]
    rw [fv, fx x hx, H.adj_comm, G.adj_comm]
    have a := induce_degree G v ⟨x,hx⟩
    have b := induce_degree H (σ v) (φ ⟨x,hx⟩)
    have hφ := iso_degree φ ⟨x,hx⟩
    have b' : (G.induce {v}ᶜ).degree ⟨x,hx⟩ +
        (if H.Adj (φ ⟨x,hx⟩) (σ v) then 1 else 0) = H.degree (φ ⟨x,hx⟩) :=
      (congrArg (· + (if H.Adj (φ ⟨x,hx⟩) (σ v) then 1 else 0)) hφ.symm).trans b
    dsimp only at a
    omega
  · by_contra! he
    exact ne (eq_of_subset_of_card_le (show B ⊆ A from fun y hy =>
      (hA y).mpr (Classical.byContradiction fun h => he y h ((hB y).mp hy))) hc.le).symm
  · by_contra! he
    exact ne (eq_of_subset_of_card_le (show A ⊆ B from fun x hx =>
      (hB x).mpr (he x ((hA x).mp hx))) hc.ge)

/-- If a set of size at most two has two distinct members, those exhaust it. -/
lemma only_pair {X : Type} [DecidableEq X] {s : Finset X} {a b : X} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) (hs : s.card ≤ 2) (x : X) :
    x ∈ s ↔ x = a ∨ x = b := by
  have sub : ({a,b} : Finset X) ⊆ s := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have he := eq_of_subset_of_card_le sub (by simpa [hne] using hs)
  rw [← he]
  simp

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

/-- In a putative non-isomorphic reconstruction, a two-valued degree
sequence must have a low vertex outside every closed neighborhood.
This holds for either member of the pair. -/
lemma low_outside (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hno : ¬ Nonempty (G ≃g H)) (d : ℕ)
    (hd : ∀ v, G.degree v = d ∨ G.degree v = d+1) :
    (∀ v, ∃ y, G.degree y = d ∧ v ≠ y ∧ ¬ G.Adj v y) ∧
    (∀ u, ∃ z, H.degree z = d ∧ u ≠ z ∧ ¬ H.Adj u z) := by
  have hh (w : W) : H.degree w = d ∨ H.degree w = d+1 := by
    obtain ⟨v,rfl⟩ := σ.surjective w
    rw [deg_hyp hn G H σ cards v]
    exact hd v
  constructor
  · intro v
    obtain ⟨f,_,_,bal,⟨y,hy,hy'⟩,_⟩ := compare_card hn G H σ cards hno v
    have e := bal y
    rw [if_pos hy',if_neg hy] at e
    refine ⟨y, ?_, fun h => hy'.ne (congrArg f h), hy⟩
    have := hd y
    have := hh (f y)
    omega
  · intro u
    obtain ⟨v,rfl⟩ := σ.surjective u
    obtain ⟨f,hf,_,bal,_,⟨z,hz,hz'⟩⟩ := compare_card hn G H σ cards hno v
    have e := bal z
    rw [if_neg hz',if_pos hz] at e
    rw [← hf]
    refine ⟨f z, ?_, fun h => hz.ne (f.injective h), hz'⟩
    have := hd z
    have := hh (f z)
    omega

/-- Two vertices of the lower degree cannot be adjacent or have a common
neighbor when one of them lies outside every closed neighborhood. -/
lemma separated (G : SimpleGraph V) (d : ℕ) {a b : V}
    (low : ∀ x, G.degree x = d ↔ x = a ∨ x = b)
    (outside : ∀ v, ∃ y, G.degree y = d ∧ v ≠ y ∧ ¬ G.Adj v y) :
    ¬ G.Adj a b ∧ ∀ x, G.Adj a x → ¬ G.Adj b x := by
  constructor
  · obtain ⟨y,hy,ne,h⟩ := outside a
    rcases (low y).mp hy with rfl | rfl
    · exact (ne rfl).elim
    · exact h
  · intro x hax hbx
    obtain ⟨y,hy,_,h⟩ := outside x
    rcases (low y).mp hy with rfl | rfl
    · exact h hax.symm
    · exact h hbx.symm

/-- A card at a lower-degree vertex or at any neighbor determines all
attachments except one. In any non-isomorphic reconstruction the lost
edge to z must be replaced by an edge to the other exceptional vertex b. -/
lemma pivot (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hno : ¬ Nonempty (G ≃g H)) (d : ℕ) (a b : V)
    (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (low : ∀ x, G.degree x = d ↔ x = a ∨ x = b)
    (outside : ∀ w, ∃ y, H.degree y = d ∧ w ≠ y ∧ ¬ H.Adj w y)
    (v : V) (hv : v = a ∨ G.Adj a v) :
    ∃ (z : V) (f : V ≃ W), G.Adj v z ∧ G.degree z = d+1 ∧
      (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, H.Adj (f v) (f x) ↔ (G.Adj v x ∧ x ≠ z) ∨ x = b) ∧
      (v ≠ a → ¬ G.Adj a z) ∧
      (∀ x, G.Adj a x → x ≠ v → ¬ G.Adj z x) := by
  obtain ⟨f,fv,off,bal,⟨y,gy,hy⟩,⟨z,gz,hz⟩⟩ := compare_card hn G H σ cards hno v
  have hh (w : W) : H.degree w = d ∨ H.degree w = d+1 := by
    obtain ⟨x,rfl⟩ := σ.surjective w
    rw [deg_hyp hn G H σ cards x]
    exact hd x
  have ha : G.degree a = d := (low a).mpr (Or.inl rfl)
  have stay : H.degree (f a) = d := by
    rcases hv with h | h
    · rw [← h, fv, deg_hyp hn G H σ cards v, h, ha]
    · have e := bal a
      rw [if_pos h.symm] at e
      have := hh (f a)
      split at e <;> omega
  have drop (i : V) (hi : G.Adj v i) (no : ¬ H.Adj (f v) (f i)) :
      G.degree i = d+1 ∧ H.degree (f i) = d := by
    have e := bal i
    rw [if_pos hi, if_neg no] at e
    have := hh (f i)
    have := hd i
    omega
  have gain (i : V) (hi : ¬ G.Adj v i) (yes : H.Adj (f v) (f i)) : i = b := by
    have e := bal i
    rw [if_neg hi, if_pos yes] at e
    have := hh (f i)
    have := hd i
    rcases (low i).mp (by omega) with eq | eq
    · subst i
      omega
    · exact eq
  have yb := gain y gy hy
  subst y
  obtain ⟨dz,lz⟩ := drop z gz hz
  have az : a ≠ z := by rintro rfl; omega
  have only (w : W) : H.degree w = d ↔ w = f a ∨ w = f z := by
    have two (c : W) : H.degree c = d ↔ c = σ a ∨ c = σ b := by
      obtain ⟨i,rfl⟩ := σ.surjective c
      rw [deg_hyp hn G H σ cards i, low, σ.injective.eq_iff, σ.injective.eq_iff]
    rw [two]
    simpa only [mem_insert, mem_singleton] using only_pair (s := ({σ a,σ b} : Finset W)) (a := f a) (b := f z)
      (by simpa using (two (f a)).mp stay)
      (by simpa using (two (f z)).mp lz)
      (fun e => az (f.injective e)) card_le_two w
  have same (x : V) (h : G.Adj v x) (h' : x ≠ z) : H.Adj (f v) (f x) := by
    by_contra hb
    obtain ⟨hdx,lx⟩ := drop x h hb
    rcases (only (f x)).mp lx with e | e
    · have := f.injective e
      subst x
      omega
    · exact h' (f.injective e)
  obtain ⟨ne,sep⟩ := separated H d only outside
  refine ⟨z,f,gz,dz,off,?_,?_,?_⟩
  · intro x
    constructor
    · intro h
      by_cases g : G.Adj v x
      · exact Or.inl ⟨g, fun e => hz (e ▸ h)⟩
      · exact Or.inr (gain x g h)
    · rintro (⟨h,h'⟩ | rfl)
      · exact same x h h'
      · exact hy
  · intro h e
    exact ne ((off a (Ne.symm h) z gz.ne.symm).mp e)
  · intro x hax hx hzx
    have j : H.Adj (f a) (f x) := by
      by_cases he : v = a
      · subst v; exact same x hax hzx.ne.symm
      · exact (off a (Ne.symm he) x hx).mp hax
    exact sep (f x) j ((off z gz.ne.symm x hx).mp hzx)

/-- The isolated neighbor u has d+1 neighbors disjoint from N(a).
Each other member of N(a) forces its own vertex outside both sets.
An extra set R can be counted if no edge joins R to N(a). -/
lemma sparse_bound (G : SimpleGraph V) (d : ℕ) (a b : V)
    (da : G.degree a = d) (nab : ¬ G.Adj a b)
    (sep : ∀ x, G.Adj a x → ¬ G.Adj b x)
    (isolated : ∃ u, G.Adj a u ∧ G.degree u = d+1 ∧
      ∀ x, G.Adj a x → ¬ G.Adj u x)
    (priv : ∀ x, G.Adj a x → ∃ z, z ≠ b ∧ ¬ G.Adj a z ∧ G.Adj x z ∧
      ∀ t, G.Adj a t → G.Adj t z → t = x)
    (R : Finset V) (free : ∀ z ∈ R, z ≠ b ∧ ¬ G.Adj a z ∧
      ∀ x, G.Adj a x → ¬ G.Adj x z) :
    3*d + 1 + R.card ≤ Fintype.card V := by
  obtain ⟨u,hu,du,iso⟩ := isolated
  let A := G.neighborFinset a
  let U := G.neighborFinset u
  have ma (x : V) : x ∈ A ↔ G.Adj a x := mem_neighborFinset _ _ _
  have mu (x : V) : x ∈ U ↔ G.Adj u x := mem_neighborFinset _ _ _
  have ca : A.card = d := (card_neighborFinset_eq_degree G a).trans da
  have cu : U.card = d+1 := (card_neighborFinset_eq_degree G u).trans du
  have hdis : Disjoint A U := Finset.disjoint_left.mpr fun z hz h => iso z ((ma z).mp hz) ((mu z).mp h)
  have hub : b ∉ A ∪ U := by
    rw [mem_union,ma,mu]
    exact fun h => h.elim nab (fun t => sep u hu t.symm)
  have he : (A.erase u).card + 1 = d :=
    (card_erase_add_one ((ma u).mpr hu)).trans ca
  let : Nonempty V := ⟨a⟩
  choose! f hf using priv
  have inj : Set.InjOn f (↑(A.erase u) : Set V) := by
    intro x hx y hy eq
    have hax := (ma x).mp (mem_erase.mp hx).2
    have hay := (ma y).mp (mem_erase.mp hy).2
    exact (hf y hay).2.2.2 x hax (eq ▸ (hf x hax).2.2.1)
  let P := (A.erase u).image f
  have cp : P.card + 1 = d := by rw [show P.card = _ from card_image_of_injOn inj,he]
  have dis : Disjoint (insert b (A ∪ U)) P := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hne,ha⟩ := mem_erase.mp hx
    obtain ⟨nb,na,_,uniq⟩ := hf x ((ma x).mp ha)
    rw [mem_insert,mem_union,ma,mu] at hz
    exact hz.elim nb (fun q => q.elim na (fun e => hne (uniq u hu e).symm))
  have dr : Disjoint (insert b (A ∪ U) ∪ P) R := by
    apply Finset.disjoint_left.mpr
    intro z hz hr
    obtain ⟨nb,na,nx⟩ := free z hr
    rcases mem_union.mp hz with h | h
    · rw [mem_insert,mem_union,ma,mu] at h
      exact h.elim nb (fun q => q.elim na (nx u hu))
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have hax := (ma x).mp (mem_erase.mp hx).2
      exact nx x hax (hf x hax).2.2.1
  have le := card_le_univ (insert b (A ∪ U) ∪ P ∪ R)
  rw [card_union_of_disjoint dr,card_union_of_disjoint dis,card_insert_of_notMem hub,
      card_union_of_disjoint hdis,ca,cu] at le
  omega

/-- Every neighbor of either exceptional vertex has a private neighbor
outside its closed neighborhood. The deletion of the exceptional vertex
itself forces an isolated neighbor and identifies the possible edge move. -/
lemma local_shape (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hno : ¬ Nonempty (G ≃g H)) (d : ℕ) (a b : V)
    (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (low : ∀ x, G.degree x = d ↔ x = a ∨ x = b)
    (outside : ∀ w, ∃ y, H.degree y = d ∧ w ≠ y ∧ ¬ H.Adj w y) :
    (∃ (u : V) (f : V ≃ W), G.Adj a u ∧ G.degree u = d+1 ∧
      (∀ x, G.Adj a x → ¬ G.Adj u x) ∧
      (∀ x, x ≠ a → ∀ y, y ≠ a → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
      (∀ x, H.Adj (f a) (f x) ↔ (G.Adj a x ∧ x ≠ u) ∨ x = b)) ∧
    (∀ x, G.Adj a x → ∃ z, z ≠ b ∧ ¬ G.Adj a z ∧ G.Adj x z ∧
      ∀ t, G.Adj a t → G.Adj t z → t = x) := by
  constructor
  · obtain ⟨u,f,h,dg,off,atv,_,iso⟩ :=
      pivot hn G H σ cards hno d a b hd low outside a (.inl rfl)
    exact ⟨u,f,h,dg,fun x hx => iso x hx hx.ne.symm,off,atv⟩
  · intro x hx
    obtain ⟨z,_,hz,dz,_,_,na,p⟩ :=
      pivot hn G H σ cards hno d a b hd low outside x (.inr hx)
    have db : G.degree b = d := (low b).mpr (Or.inr rfl)
    refine ⟨z, ?_, na hx.ne.symm, hz, ?_⟩
    · rintro rfl
      omega
    · intro t ht h
      exact Classical.byContradiction fun e => p t ht e h.symm

/-- A simple path between the two leaves saturates the degree bound
at every one of its vertices, hence it spans the connected graph. -/
lemma path_form (G : SimpleGraph V) (hg : G.Connected) (a b : V) (ne : a ≠ b)
    (da : G.degree a = 1) (db : G.degree b = 1) (hi : ∀ x, G.degree x ≤ 2) :
    ∃ n, Nonempty (pathGraph n ≃g G) := by
  obtain ⟨p,hp⟩ := hg.exists_isPath a b
  have pos : 0 < p.length := by
    by_contra! e
    have h := p.getVert_length
    rw [show p.length = 0 by omega,p.getVert_zero] at h
    exact ne h
  let g (i : Fin (p.length+1)) := p.getVert i.val
  have inj : Function.Injective g := by
    intro i j h
    exact Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) h)
  have extend (i : Fin (p.length+1)) (x : V) (h : G.Adj (g i) x) :
      ∃ j, g j = x ∧ (pathGraph (p.length+1)).Adj i j := by
    have hx : x ∈ G.neighborFinset (g i) := (mem_neighborFinset _ _ _).mpr h
    by_cases z : i.val = 0
    · let j : Fin (p.length+1) := ⟨1,by omega⟩
      have hh : G.Adj (g i) (g j) := by
        change G.Adj (p.getVert i.val) (p.getVert 1)
        rw [z]
        exact p.adj_getVert_succ pos
      have one : (G.neighborFinset (g i)).card ≤ 1 := by
        rw [card_neighborFinset_eq_degree,show g i = a by simp [g,z],da]
      exact ⟨j, card_le_one.mp one _ ((mem_neighborFinset _ _ _).mpr hh) _ hx,
        pathGraph_adj.mpr (Or.inl (by simp [j,z]))⟩
    let k : Fin (p.length+1) := ⟨i.val-1,by omega⟩
    have ki : k.val+1 = i.val := by simp [k]; omega
    have hk : G.Adj (g i) (g k) := by
      have h₁ := p.adj_getVert_succ (show k.val < p.length by omega)
      rw [ki] at h₁
      exact h₁.symm
    have mk := (mem_neighborFinset G _ _).mpr hk
    have adjk := pathGraph_adj.mpr (Or.inr ki)
    by_cases last : i.val = p.length
    · have one : (G.neighborFinset (g i)).card ≤ 1 := by
        rw [card_neighborFinset_eq_degree,show g i = b by simp [g,last],db]
      exact ⟨k,card_le_one.mp one _ mk _ hx,adjk⟩
    let j : Fin (p.length+1) := ⟨i.val+1,by omega⟩
    have hj : G.Adj (g i) (g j) := p.adj_getVert_succ (show i.val < p.length by omega)
    have mj := (mem_neighborFinset G _ _).mpr hj
    have neq : g k ≠ g j := by
      intro e
      have hval := congrArg Fin.val (inj e)
      change k.val = i.val+1 at hval
      omega
    have two : (G.neighborFinset (g i)).card ≤ 2 := by
      rw [card_neighborFinset_eq_degree]
      exact hi _
    rcases (only_pair mk mj neq two x).mp hx with e | e
    · exact ⟨k,e.symm,adjk⟩
    · exact ⟨j,e.symm,pathGraph_adj.mpr (.inl rfl)⟩
  have reaches (v t : V) (q : G.Walk v t) (ht : ∃ i, g i = t) : ∃ i, g i = v := by
    induction q with
    | nil => exact ht
    | cons e _ ih =>
      obtain ⟨i,hi'⟩ := ih ht
      obtain ⟨j,hj,_⟩ := extend i _ (hi'.symm ▸ e.symm)
      exact ⟨j,hj⟩
  have surj : Function.Surjective g := fun v =>
    reaches v a (hg v a).some ⟨⟨0,by omega⟩,p.getVert_zero⟩
  refine ⟨_,⟨⟨Equiv.ofBijective g ⟨inj,surj⟩, ?_⟩⟩⟩
  intro i j
  change G.Adj (g i) (g j) ↔ (pathGraph (p.length+1)).Adj i j
  constructor
  · intro h
    obtain ⟨k,hk,hki⟩ := extend i _ h
    exact inj hk ▸ hki
  · intro h
    rcases pathGraph_adj.mp h with e | e
    · have h' := p.adj_getVert_succ (show i.val < p.length by omega)
      rw [e] at h'
      exact h'
    · have h' := p.adj_getVert_succ (show j.val < p.length by omega)
      rw [e] at h'
      exact h'.symm

/-- The lower degree one case already reconstructs. A leaf card is
connected, so its partner and its reattachment are connected as well. -/
lemma leaves (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : G.Connected) (σ : V ≃ W)
    (cards : ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (a b : V) (ne : a ≠ b)
    (da : G.degree a = 1) (db : G.degree b = 1) (hi : ∀ x, G.degree x ≤ 2) :
    Nonempty (G ≃g H) := by
  have deg := deg_hyp hn G H σ cards
  have dha := (deg a).trans da
  have dhb := (deg b).trans db
  obtain ⟨φ⟩ := cards a
  have hc := φ.connected_iff.mp (hg.induce_compl_singleton_of_degree_eq_one da)
  obtain ⟨z,hz⟩ := card_pos.mp
    (show 0 < (H.neighborFinset (σ a)).card by rw [card_neighborFinset_eq_degree,dha]; decide)
  have he := (mem_neighborFinset H _ _).mp hz
  have reach (w : W) : H.Reachable (σ a) w := by
    by_cases hw : w = σ a
    · exact hw ▸ Reachable.refl _
    have h := hc ⟨z,he.ne.symm⟩ ⟨w,hw⟩
    exact he.reachable.trans (h.map (Embedding.induce ({σ a}ᶜ : Set W)).toHom)
  have hcH : H.Connected := { preconnected := fun x y => (reach x).symm.trans (reach y), nonempty := ⟨σ a⟩ }
  have him (w : W) : H.degree w ≤ 2 := by
    obtain ⟨v,rfl⟩ := σ.surjective w
    rw [deg v]
    exact hi v
  obtain ⟨n,⟨e⟩⟩ := path_form G hg a b ne da db hi
  obtain ⟨m,⟨f⟩⟩ := path_form H hcH (σ a) (σ b) (σ.injective.ne ne) dha dhb him
  have eq : n = m := by
    simpa using Fintype.card_congr ((e.toEquiv.trans σ).trans f.toEquiv.symm)
  subst m
  exact ⟨e.symm.trans f⟩


end ExceptionalPair

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R2_H1_R1

open ExceptionalPair

/-- The exceptional vertices have distance three. Count also the
neighbors of b with no neighbor in the first neighborhood. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      (d : ℕ) (a b : V), 2 ≤ d → a ≠ b → G.Connected → Gᶜ.Connected →
    (∀ x, G.degree x = d ∨ G.degree x = d+1) →
    (∀ x, G.degree x = d ↔ x = a ∨ x = b) →
    ¬ G.Adj a b → (∀ x, G.Adj a x → ¬ G.Adj b x) →
    (∃ x y, G.Adj a x ∧ G.Adj b y ∧ G.Adj x y) →
    3*d + 1 + ((G.neighborFinset b).filter (fun y => ∀ x, G.Adj a x → ¬ G.Adj x y)).card ≤ Fintype.card V →
    Hypomorphic G H →
    (∀ i j, (i = a ∧ j = b) ∨ (i = b ∧ j = a) →
      ∀ v, v = i ∨ G.Adj i v →
      ∃ (z : V) (f : V ≃ W), G.Adj v z ∧ G.degree z = d+1 ∧
        (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
        (∀ x, H.Adj (f v) (f x) ↔ (G.Adj v x ∧ x ≠ z) ∨ x = j) ∧
        (v ≠ i → ¬ G.Adj i z) ∧
        (∀ x, G.Adj i x → x ≠ v → ¬ G.Adj z x)) →
    Nonempty (G ≃g H)

/-- The exceptional vertices have distance at least four. In this
case the entire neighborhood of b contributes to the lower bound. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      (d : ℕ) (a b : V), 2 ≤ d → a ≠ b → G.Connected → Gᶜ.Connected →
    (∀ x, G.degree x = d ∨ G.degree x = d+1) →
    (∀ x, G.degree x = d ↔ x = a ∨ x = b) →
    ¬ G.Adj a b → (∀ x, G.Adj a x → ¬ G.Adj b x) →
    (∀ x y, G.Adj a x → G.Adj b y → ¬ G.Adj x y) →
    4*d + 1 ≤ Fintype.card V →
    Hypomorphic G H →
    (∀ i j, (i = a ∧ j = b) ∨ (i = b ∧ j = a) →
      ∀ v, v = i ∨ G.Adj i v →
      ∃ (z : V) (f : V ≃ W), G.Adj v z ∧ G.degree z = d+1 ∧
        (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
        (∀ x, H.Adj (f v) (f x) ↔ (G.Adj v x ∧ x ≠ z) ∨ x = j) ∧
        (v ≠ i → ¬ G.Adj i z) ∧
        (∀ x, G.Adj i x → x ≠ v → ¬ G.Adj z x)) →
    Nonempty (G ≃g H)


/-- Necessary conditions on any non-isomorphic reconstruction when the
lower degree occurs at most twice. The two exceptional vertices cannot
be joined by a path of length one or two. Every card at either vertex
or one of its neighbors requires a one-edge change. -/
lemma sparse_obstruction {V W : Type} [Fintype V] [Fintype W]
    (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : G.Connected) (deck : Hypomorphic G H)
    (d : ℕ) (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (sm : (univ.filter (fun x => G.degree x = d)).card ≤ 2)
    (no : ¬ Nonempty (G ≃g H)) :
    ∃ a b, 2 ≤ d ∧ a ≠ b ∧
      (∀ x, G.degree x = d ↔ x = a ∨ x = b) ∧
      ¬ G.Adj a b ∧ (∀ x, G.Adj a x → ¬ G.Adj b x) ∧
      3*d + 1 + ((G.neighborFinset b).filter
        (fun y => ∀ x, G.Adj a x → ¬ G.Adj x y)).card ≤ Fintype.card V ∧
      (∀ i j, (i = a ∧ j = b) ∨ (i = b ∧ j = a) →
      ∀ v, v = i ∨ G.Adj i v →
      ∃ (z : V) (f : V ≃ W), G.Adj v z ∧ G.degree z = d+1 ∧
        (∀ x, x ≠ v → ∀ y, y ≠ v → (G.Adj x y ↔ H.Adj (f x) (f y))) ∧
        (∀ x, H.Adj (f v) (f x) ↔ (G.Adj v x ∧ x ≠ z) ∨ x = j) ∧
        (v ≠ i → ¬ G.Adj i z) ∧
        (∀ x, G.Adj i x → x ≠ v → ¬ G.Adj z x)) := by
  obtain ⟨σ,cards⟩ := deck
  obtain ⟨outside,hout⟩ := low_outside hn G H σ cards no d hd
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨a,da,_,_⟩ := outside v
  obtain ⟨b,db,ne,_⟩ := outside a
  have low (x : V) : G.degree x = d ↔ x = a ∨ x = b := by
    have h := only_pair (s := univ.filter (fun t => G.degree t = d))
      (mem_filter.mpr ⟨mem_univ _,da⟩) (mem_filter.mpr ⟨mem_univ _,db⟩) ne sm x
    simpa using h
  have ge : 2 ≤ d := by
    by_contra! small
    have hpos := (hg a b).degree_pos_left ne
    have eq : d = 1 := by omega
    rw [eq] at da db hd
    exact no (leaves hn G H hg σ cards a b ne da db (fun t => by have := hd t; omega))
  obtain ⟨nab,sep⟩ := separated G d low outside
  obtain ⟨⟨u,_,hu,du,iso,_,_⟩,priv⟩ := local_shape hn G H σ cards no d a b hd low hout
  have bound := sparse_bound G d a b da nab sep ⟨u,hu,du,iso⟩ priv
  have moves (i j : V) (hij : (i = a ∧ j = b) ∨ (i = b ∧ j = a)) :=
    pivot hn G H σ cards no d i j hd (fun x => by
      rw [low]
      rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto) hout
  refine ⟨a,b,ge,ne,low,nab,sep,bound _ ?_,moves⟩
  intro z hz
  obtain ⟨mem,far⟩ := mem_filter.mp hz
  have hb := (mem_neighborFinset G b z).mp mem
  exact ⟨hb.ne.symm, fun ha => sep z ha hb, far⟩

/-- Dense bidegreed graphs with at most two exceptional vertices of
the smaller degree reconstruct from the deck. -/
lemma dense_reconstructible {V W : Type} [Fintype V] [Fintype W]
    (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : G.Connected) (deck : Hypomorphic G H)
    (d : ℕ) (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (sm : (univ.filter (fun x => G.degree x = d)).card ≤ 2)
    (near : Fintype.card V ≤ 3*d) :
    Nonempty (G ≃g H) := by
  by_contra no
  obtain ⟨_,_,_,_,_,_,_,le,_⟩ := sparse_obstruction hn G H hg deck d hd sm no
  omega


lemma lower_pair {V W : Type} [Fintype V] [Fintype W] (h₁ : H1) (h₂ : H2)
    (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hg : G.Connected) (hgc : Gᶜ.Connected) (deck : Hypomorphic G H)
    (d : ℕ) (hd : ∀ x, G.degree x = d ∨ G.degree x = d+1)
    (sm : (univ.filter (fun x => G.degree x = d)).card ≤ 2) :
    Nonempty (G ≃g H) := by
  by_cases near : Fintype.card V ≤ 3*d
  · exact dense_reconstructible hn G H hg deck d hd sm near
  by_contra no
  obtain ⟨a,b,ge,ne,low,nab,sep,bound,moves⟩ := sparse_obstruction hn G H hg deck d hd sm no
  by_cases close : ∃ x y, G.Adj a x ∧ G.Adj b y ∧ G.Adj x y
  · exact no (h₁ G H d a b ge ne hg hgc hd low nab sep close bound deck moves)
  · have far (x y : V) (hx : G.Adj a x) (hy : G.Adj b y) : ¬ G.Adj x y :=
      fun h => close ⟨x,y,hx,hy,h⟩
    have ef : ((G.neighborFinset b).filter (fun y => ∀ x, G.Adj a x → ¬ G.Adj x y)) =
        G.neighborFinset b := filter_true_of_mem fun y hy x hx =>
      far x y hx ((mem_neighborFinset G b y).mp hy)
    rw [ef,card_neighborFinset_eq_degree,(low b).mpr (.inr rfl)] at bound
    exact no (h₂ G H d a b ge ne hg hgc hd low nab sep far (by omega) deck moves)

-- Credit: @cj-55m
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/25940
-- The following private complement lemmas are reproduced from R2.
private theorem complement_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Nonempty (Gᶜ ≃g Hᶜ) := by
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro a b
  change (f a ≠ f b ∧ ¬ H.Adj (f a) (f b)) ↔ (a ≠ b ∧ ¬ G.Adj a b)
  exact and_congr (not_congr f.injective.eq_iff) (not_congr f.map_rel_iff)

private theorem induce_complement {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (Gᶜ).induce S = (G.induce S)ᶜ := by
  ext a b
  change ((a : V) ≠ (b : V) ∧ ¬ G.Adj a b) ↔ (a ≠ b ∧ ¬ G.Adj a b)
  exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl

private theorem complement_hypomorphic {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Hypomorphic G H) : Hypomorphic Gᶜ Hᶜ := by
  obtain ⟨σ, cards⟩ := h
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨f⟩ := cards v
  rw [induce_complement, induce_complement]
  exact complement_iso f
theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R2.H1 := by
  intro h₁ h₂ V W _ _ hn G H _ hg hgc deck bad hdeg rare
  have mixed (v : V) : ∃ x y : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree x = (G.induce {v}ᶜ).degree y ∧
      G.Adj x v ∧ ¬ G.Adj y v := by
    obtain ⟨x,y,_,e,h,h',_⟩ := bad v
    exact ⟨x,y,e,h,h'⟩
  obtain ⟨d,lt,hd⟩ := consecutive hn G hdeg mixed
  obtain ⟨r,pos,sm⟩ := rare
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have dx := (mem_filter.mp hx).2
  rcases hd x with he | he
  · have hr : r = d := dx.symm.trans he
    rw [hr] at sm
    exact lower_pair h₁ h₂ hn G H hg hgc deck d hd sm
  · have hr : r = d+1 := dx.symm.trans he
    rw [hr] at sm
    let c := Fintype.card V - 1 - (d+1)
    let : DecidableRel Gᶜ.Adj := fun _ _ => Classical.propDecidable _
    have dual (x : V) : Gᶜ.degree x = c ∨ Gᶜ.degree x = c+1 := by
      rw [degree_compl]
      unfold c
      have := hd x
      omega
    have small : (univ.filter (fun x => Gᶜ.degree x = c)).card ≤ 2 := by
      refine le_trans (card_le_card ?_) sm
      intro y hy
      obtain ⟨h,m⟩ := mem_filter.mp hy
      apply mem_filter.mpr
      refine ⟨h,?_⟩
      rw [degree_compl] at m
      unfold c at m
      have := hd y
      omega
    obtain ⟨e⟩ := lower_pair h₁ h₂ hn Gᶜ Hᶜ hgc (by simpa using hg)
      (complement_hypomorphic deck) c dual small
    simpa using complement_iso e

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R2_H1_R1
