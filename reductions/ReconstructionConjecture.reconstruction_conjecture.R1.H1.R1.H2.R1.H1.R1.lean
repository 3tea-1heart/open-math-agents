import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G K : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)),
    (∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ)) → ∀ x, G.degree x = K.degree (σ x) ∧ ∀ d,
      (∑ y, if G.Adj y x ∧ G.degree y = d then (1 : ℕ) else 0) =
      ∑ y, if K.Adj y (σ x) ∧ K.degree y = d then (1 : ℕ) else 0

def H2 : Prop :=
  ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)),
    (∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ)) → ∀ x k, k < n →
      ((G.cliqueFinset k).filter (fun s => x ∈ s)).card =
      ((K.cliqueFinset k).filter (fun s => σ x ∈ s)).card

-- Align one card by renaming vertices of the second graph. The new deck permutation fixes v.
def H3 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), Hypomorphic G H → ¬ Nonempty (G ≃g H) →
    ∀ v, ∃ (K : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)),
      (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧ (∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
      ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)) ∧ ¬ Nonempty (G ≃g K) ∧ σ v = v ∧ (∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ))


-- Only graphs with a nonisomorphic move at EVERY vertex remain.
-- At the first interval, only cliques of the prescribed size can be used.
-- Each new neighbor must reach beyond a lost one of prescribed degree.
-- It suffices to distinguish these cliques by one card multiplicity each.
-- Even the neighbor degree test alone eliminates all eligible graph atlas
-- examples through order seven, including ones with no degree-completable card.
def H4 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (l r : Fin n → ℝ),
    (∀ x, l x ≤ r x) →
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x) →
    G.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    let B := fun (J : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) =>
      ∑ y, if J.Adj y x ∧ J.degree y = d then (1 : ℕ) else 0
    let C := fun (J : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) =>
      ((J.cliqueFinset k).filter (fun s => x ∈ s)).card
    let Move := fun (v : Fin n) (K : SimpleGraph (Fin n)) =>
      (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧
      (∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
      ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)) ∧
      ¬ Nonempty (G ≃g K) ∧ ∃ σ : Equiv.Perm (Fin n), σ v = v ∧
      (∀ x, G.degree x = K.degree (σ x) ∧ ∀ d, B G x d = B K (σ x) d) ∧
      (∀ x k, k < n → C G x k = C K (σ x) k) ∧
      (∀ x k, k < n → C Gᶜ x k = C Kᶜ (σ x) k)
    let copies := fun (x : Fin n) (J : SimpleGraph (Fin n)) =>
      ∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g J.induce {y}ᶜ) then (1 : ℕ) else 0
    (∀ v, ∃ K, Move v K) →
    ∀ v, (∀ x, r v ≤ r x) → ∀ s : Finset (Fin n), v ∉ s →
    G.IsNClique (G.degree v) s → 
    let J := SimpleGraph.fromRel fun a b => (a = v ∧ b ∈ s) ∨ (a ≠ v ∧ b ≠ v ∧ G.Adj a b)
    Move v J →
    (∀ b ∈ s, ¬ G.Adj v b → ∃ a, G.Adj v a ∧ a ∉ s ∧
      G.degree a = G.degree b + 1 ∧ ∃ z, G.Adj b z ∧ r a < l z) →
    ∃ x, copies x G ≠ copies x J

variable {n : ℕ}

private theorem complCards {G K : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : (∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ))) : (∀ x, Nonempty ((Gᶜ).induce {x}ᶜ ≃g (Kᶜ).induce {σ x}ᶜ)) := by
  intro x
  obtain ⟨f⟩ := h x
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro a b
  change ((f a).val ≠ (f b).val ∧ ¬ K.Adj (f a).val (f b).val) ↔
    (a.val ≠ b.val ∧ ¬ G.Adj a.val b.val)
  have he : (f a).val = (f b).val ↔ a.val = b.val := by
    rw [Subtype.val_injective.eq_iff, f.injective.eq_iff, Subtype.val_injective.eq_iff]
  exact and_congr (not_congr he) (not_congr f.map_rel_iff)

private theorem copies_eq {G K : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : (∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ))) (x : Fin n) : (∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g G.induce {y}ᶜ) then (1 : ℕ) else 0) = (∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g K.induce {y}ᶜ) then (1 : ℕ) else 0) := by
  rw [← Equiv.sum_comp σ (fun y => if Nonempty (G.induce {x}ᶜ ≃g K.induce {y}ᶜ)
    then (1 : ℕ) else 0)]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨f⟩ := h y
  have he : Nonempty (G.induce {x}ᶜ ≃g G.induce {y}ᶜ) ↔
      Nonempty (G.induce {x}ᶜ ≃g K.induce {σ y}ᶜ) :=
    ⟨fun ⟨g⟩ => ⟨g.trans f⟩, fun ⟨g⟩ => ⟨g.trans f.symm⟩⟩
  simp only [he]

private theorem recover {G K : SimpleGraph (Fin n)} {v : Fin n} (h : (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b))) :
    (SimpleGraph.fromRel fun a b => (a = v ∧ b ∈ K.neighborFinset v) ∨ (a ≠ v ∧ b ≠ v ∧ G.Adj a b)) = K := by
  ext a b
  by_cases ha : a = v
  · subst a
    by_cases hb : b = v
    · subst b; simp
    simp [hb, Ne.symm hb]
  by_cases hb : b = v
  · subst b
    simp [ha, Ne.symm ha, adj_comm]
  have ab := h a b ha hb
  have ba := h b a hb ha
  simp only [SimpleGraph.fromRel_adj, ha, hb, ne_eq, not_false_eq_true,
    false_and, true_and, false_or, ab, ba, K.adj_comm (u := b) (v := a), or_self]
  exact and_iff_right_of_imp fun x => x.ne

private theorem changedDegree {G K : SimpleGraph (Fin n)} {v b : Fin n}
    (h : (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b))) (gb : ¬ G.Adj v b) (kb : K.Adj v b) :
    K.degree b = G.degree b + 1 := by
  have eq : K.neighborFinset b = insert v (G.neighborFinset b) := by
    ext x
    by_cases hx : x = v
    · subst x; simp [kb.symm]
    simp [hx, h b x kb.ne.symm hx]
  rw [← card_neighborFinset_eq_degree, eq, card_insert_of_notMem, card_neighborFinset_eq_degree]
  exact fun hv => gb ((mem_neighborFinset _ _ _).mp hv).symm

-- If b is gained, some lost neighbor a has the same degree in the common card.
private theorem lost {G K : SimpleGraph (Fin n)} {v b : Fin n}
    (h : (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b))) (same : ∀ d, (∑ y, if G.Adj y v ∧ G.degree y = d then (1 : ℕ) else 0) =
      ∑ y, if K.Adj y v ∧ K.degree y = d then (1 : ℕ) else 0)
    (gb : ¬ G.Adj v b) (kb : K.Adj v b) :
    ∃ a, G.Adj v a ∧ ¬ K.Adj v a ∧ G.degree a = K.degree b := by
  let A := univ.filter (fun x => G.Adj x v ∧ G.degree x = K.degree b)
  let B := univ.filter (fun x => K.Adj x v ∧ K.degree x = K.degree b)
  have eq : A.card = B.card := by
    have he := same (K.degree b)
    simpa only [sum_boole, Nat.cast_id] using he
  by_contra! bad
  have sub : A ⊆ B := by
    intro a ha
    obtain ⟨ga, da⟩ := (mem_filter.mp ha).2
    have ka : K.Adj a v := by
      by_contra ha'
      exact bad a ga.symm (fun h' => ha' h'.symm) da
    have en : G.neighborFinset a = K.neighborFinset a := by
      ext x
      by_cases hx : x = v
      · subst x; simp [ga, ka]
      exact (mem_neighborFinset _ _ _).trans ((h a x ga.ne hx).trans (mem_neighborFinset _ _ _).symm)
    exact mem_filter.mpr ⟨mem_univ _, ka, (congrArg Finset.card en.symm).trans da⟩
  have eb : b ∈ B := mem_filter.mpr ⟨mem_univ _, kb.symm, rfl⟩
  rw [← eq_of_subset_of_card_le sub eq.ge] at eb
  exact gb (mem_filter.mp eb).2.1.symm

-- A gain at the first interval must reach past its matched lost interval.
-- Otherwise the new closed neighborhood of b lies in the old one of a.
-- Equal cardinalities would make them twins in the card.
private theorem reaches {G K : SimpleGraph (Fin n)} {v a b : Fin n}
    {l r : Fin n → ℝ} (lr : ∀ x, l x ≤ r x)
    (adj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x)
    (first : ∀ x, r v ≤ r x) (h : (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b))) (red : (∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
      ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)))
    (ga : G.Adj v a) (ka : ¬ K.Adj v a) (gb : ¬ G.Adj v b) (kb : K.Adj v b)
    (eq : G.degree a = K.degree b) : ∃ z, G.Adj b z ∧ r a < l z := by
  have la := ((adj v a).mp ga).2.2
  have lb : r v < l b := lt_of_not_ge fun e => gb ((adj v b).mpr
    ⟨kb.ne, (lr v).trans (first b), e⟩)
  by_contra! no
  have bound : l b ≤ r a := by
    by_contra! far
    have sub : K.neighborFinset b ⊆ G.neighborFinset a := by
      intro z hz
      apply (mem_neighborFinset _ _ _).mpr
      by_cases zv : z = v
      · rw [zv]; exact ga.symm
      have bz := (h b z kb.ne.symm zv).mpr ((mem_neighborFinset _ _ _).mp hz)
      have az : a ≠ z := by
        intro haz
        have le := ((adj b z).mp bz).2.1
        rw [← haz] at le
        exact far.not_ge le
      exact (adj a z).mpr ⟨az, la.trans (first z), no z bz⟩
    have same := eq_of_subset_of_card_le sub (by
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, eq])
    apply red a b ga ka gb kb
    intro z zv _ _
    have he := Finset.ext_iff.mp same z
    rw [mem_neighborFinset, mem_neighborFinset, ← h b z kb.ne.symm zv] at he
    exact he.symm
  have sub : insert b (K.neighborFinset b) ⊆ insert a (G.neighborFinset a) := by
    intro z hz
    by_cases za : z = a
    · exact mem_insert.mpr (Or.inl za)
    refine mem_insert.mpr (Or.inr ((mem_neighborFinset _ _ _).mpr ?_))
    by_cases zv : z = v
    · rwa [zv, adj_comm]
    apply (adj a z).mpr
    refine ⟨Ne.symm za, la.trans (first z), ?_⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact bound
    · exact no z ((h b z kb.ne.symm zv).mpr ((mem_neighborFinset _ _ _).mp hz))
  have same := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self a),
      card_insert_of_notMem (K.notMem_neighborFinset_self b),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, eq])
  apply red a b ga ka gb kb
  intro z zv za zb
  have he := Finset.ext_iff.mp same z
  simp only [mem_insert, za, zb, false_or, mem_neighborFinset, ← h b z kb.ne.symm zv] at he
  exact he.symm

-- A full-size clique through v consists of v and all its neighbors.
private theorem clique_transfer {G K : SimpleGraph (Fin n)} {v : Fin n}
    (h : (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b))) (deg : G.degree v = K.degree v)
    (same : ((G.cliqueFinset (G.degree v + 1)).filter (fun s => v ∈ s)).card = ((K.cliqueFinset (G.degree v + 1)).filter (fun s => v ∈ s)).card)
    (hc : G.IsClique (↑(insert v (G.neighborFinset v)) : Set (Fin n))) :
    G.IsNClique (G.degree v) (K.neighborFinset v) := by
  have pos : 0 < ((G.cliqueFinset (G.degree v + 1)).filter (fun s => v ∈ s)).card := by
    refine card_pos.mpr ⟨insert v (G.neighborFinset v), mem_filter.mpr
      ⟨mem_cliqueFinset_iff.mpr ⟨hc, ?_⟩, mem_insert_self _ _⟩⟩
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self v), card_neighborFinset_eq_degree]
  rw [same] at pos
  obtain ⟨s, hs⟩ := card_pos.mp pos
  obtain ⟨ck, vs⟩ := mem_filter.mp hs
  have cs := mem_cliqueFinset_iff.mp ck
  have sub : s ⊆ insert v (K.neighborFinset v) := by
    intro x hx
    by_cases xv : x = v
    · exact mem_insert.mpr (Or.inl xv)
    exact mem_insert.mpr (Or.inr ((mem_neighborFinset _ _ _).mpr (cs.isClique vs hx (Ne.symm xv))))
  have es := eq_of_subset_of_card_le sub (by
    rw [cs.card_eq, card_insert_of_notMem (K.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, deg])
  refine ⟨?_, (K.card_neighborFinset_eq_degree v).trans deg.symm⟩
  intro x hx y hy xy
  apply (h x y ((mem_neighborFinset _ _ _).mp hx).ne.symm ((mem_neighborFinset _ _ _).mp hy).ne.symm).mpr
  apply cs.isClique _ _ xy
  · rw [es]; exact mem_insert_of_mem hx
  · rw [es]; exact mem_insert_of_mem hy

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro stars cliques align separate n hn lo G H hint conn both hyp
  by_contra bad
  let B := fun (J : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) =>
    ∑ y, if J.Adj y x ∧ J.degree y = d then (1 : ℕ) else 0
  let C := fun (J : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) =>
    ((J.cliqueFinset k).filter (fun s => x ∈ s)).card
  let Move := fun (v : Fin n) (K : SimpleGraph (Fin n)) =>
    (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧
    (∀ a b, G.Adj v a → ¬ K.Adj v a → ¬ G.Adj v b → K.Adj v b →
    ¬ ∀ z, z ≠ v → z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z)) ∧
    ¬ Nonempty (G ≃g K) ∧ ∃ σ : Equiv.Perm (Fin n), σ v = v ∧
    (∀ x, G.degree x = K.degree (σ x) ∧ ∀ d, B G x d = B K (σ x) d) ∧
    (∀ x k, k < n → C G x k = C K (σ x) k) ∧
    (∀ x k, k < n → C Gᶜ x k = C Kᶜ (σ x) k)
  let copies := fun (x : Fin n) (J : SimpleGraph (Fin n)) =>
    ∑ y : Fin n, if Nonempty (G.induce {x}ᶜ ≃g J.induce {y}ᶜ) then (1 : ℕ) else 0
  have moves : ∀ v, ∃ K, Move v K ∧ ∀ x, copies x G = copies x K := by
    intro v
    obtain ⟨K, σ, away, red, ne, fixv, cards⟩ := align n G H hyp bad v
    exact ⟨K, ⟨away, red, ne, σ, fixv, stars n (by omega) G K σ cards,
      cliques n G K σ cards, cliques n Gᶜ Kᶜ σ (complCards cards)⟩, copies_eq cards⟩
  obtain ⟨l, r, lr, adj⟩ := hint
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨v, _, hv⟩ := univ.exists_min_image r ne
  have first : ∀ x, r v ≤ r x := fun x => hv x (mem_univ _)
  obtain ⟨K, move, eq⟩ := moves v
  have mk := move
  obtain ⟨away, red, _, σ, fixv, star, cl, _⟩ := move
  have st := star v
  have ct := cl v
  rw [fixv] at st ct
  have lt : G.degree v + 1 < n := by
    obtain ⟨u, uv, gu⟩ := (both v).2
    have nu : u ∉ insert v (G.neighborFinset v) := by simp [uv, gu]
    have small := card_lt_univ_of_notMem nu
    rwa [card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, Fintype.card_fin] at small
  have left : ∀ x ∈ insert v (G.neighborFinset v), l x ≤ r v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact lr _
    · exact ((adj v x).mp ((mem_neighborFinset _ _ _).mp hx)).2.2
  have ck := clique_transfer away st.1 (ct _ lt) (by
    intro x hx y hy xy
    exact (adj x y).mpr ⟨xy, (left x hx).trans (first y), (left y hy).trans (first x)⟩)
  have all : ∀ u, ∃ J, Move u J := by
    intro u
    obtain ⟨J, hj, _⟩ := moves u
    exact ⟨J, hj⟩
  have test := separate n hn lo G l r lr adj conn both all v first (K.neighborFinset v)
    (K.notMem_neighborFinset_self v) ck
  dsimp only at test
  rw [recover away] at test
  obtain ⟨x, hx⟩ := test mk (by
    intro b hb gb
    have kb := (mem_neighborFinset _ _ _).mp hb
    obtain ⟨a, ga, ka, da⟩ := lost away st.2 gb kb
    exact ⟨a, ga, fun h => ka ((mem_neighborFinset _ _ _).mp h), da.trans (changedDegree away gb kb),
      reaches lr adj first away red ga ka gb kb da⟩)
  exact hx (eq x)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1
