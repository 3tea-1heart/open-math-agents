import OMAReductions.R_mo_177894_R2_H1_R2

-- Reduction mo-177894.R2.H1.R2.H2.R1 of step mo-177894.R2.H1.R2.H2
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/177894
-- The two blockers were also discussed in the LTS Wiki failure record
-- on the parent problem (strategy "Replace a cyclic triangle module").

/-!
# Critical cuts and two new vertices

Work on the exterior E, with Y = E \ X. Write P(U,D) for the points of U
that beat D. Thus D covers U precisely when P(U,D) is empty.

Minimize the size of the exterior, then the size of X, then the number
of arcs Y → X, subject only to the two lower bounds on covers. This
gives witnesses for each x in X and for **each arc** from Y into X.

Add two vertices a → b beating respectively A and B in Y. When every
short dominating set of E lies on one side, a small dominating set in
the new tournament must use exactly one of a,b. Its old part F covers X.
The necessary condition on P(Y,F) depends on which new vertex was used.

H1 isolates a counting problem in a uniform set system. H2 is the
remaining extremal problem with critical witnesses, a bound on Y and
the obstruction for all pairs of blockers. No ambient minimum-order
assumption is made in either question.
-/

namespace OMA.R_mo_177894_R2_H1_R2_H2_R1

open Finset OMA.S_mo_177894
open scoped Classical

/-- A uniform family in Y. If a predecessor set has the minimum possible
size it belongs to the family. One predecessor set is covered by the
union of the family. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 4 ≤ r → ∀ (e : Fin n → Fin n → Prop), IsTournament e →
    ∀ (Y : Finset (Fin n)) (𝒞 : Finset (Finset (Fin n))),
      let P := fun F : Finset (Fin n) => Y.filter fun z => ∀ f ∈ F, e z f
      (∀ F ∈ 𝒞, F ⊆ Y ∧ F.card = r) →
      (∀ F ∈ 𝒞, r ≤ (P F).card ∧ ((P F).card = r → P F ∈ 𝒞)) →
      (∃ F ∈ 𝒞, ∀ p ∈ P F, ∃ G ∈ 𝒞, p ∈ G) →
      5*r + 4 ≤ 2*Y.card

/-- The critical exterior problem. In addition to the two cover tests,
each x must be isolated, each y must beat a point of X, and each arc
y → x must have a certificate containing x that misses only y.
The last hypothesis tests all choices of A and B, including overlapping
sets and the empty set. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ (n : ℕ) (e : Fin n → Fin n → Prop), IsTournament e →
    ∀ E X : Finset (Fin n), X ⊆ E →
      let Y := E \ X
      let P := fun U D : Finset (Fin n) => U.filter fun z => ∀ v ∈ D, e z v
      (∀ D ⊆ E, D.card < k → P E D = ∅ → D.card + 1 = k ∧ Disjoint D X) →
      (∀ F ⊆ E, F.card + 2 ≤ k → P X F = ∅ → F.card + 2 = k ∧ Disjoint F X) →
      (∀ S ⊆ E, S.card + 3 ≤ k → ¬ Disjoint S X → k ≤ (P X S).card) →
      (∀ x ∈ X, ∃ F ⊆ E, F.card + 2 = k ∧ ¬ Disjoint F X ∧ P X F = {x}) →
      (∀ y ∈ Y, ∃ x ∈ X, e y x) →
      (∀ y ∈ Y, ∀ x ∈ X, e y x →
        ∃ D ⊆ E, x ∈ D ∧ D.card + 1 = k ∧ P E D = {y}) →
      5*(k-2) + 4 ≤ 2*Y.card →
      (∀ A ⊆ Y, ∀ B ⊆ Y,
        (∀ D ⊆ E, D.card + 1 = k → P E D = ∅ → D ⊆ A ∨ D ⊆ B) →
        ∃ F ⊆ Y, F.card + 2 = k ∧ P X F = ∅ ∧
          (P Y F ⊆ A ∨ (P Y F ⊆ B ∧ ¬ F ⊆ A))) →
      ∃ m < E.card + 3, ∃ t : Fin m → Fin m → Prop,
        IsTournament t ∧ ∀ D, Dominates t D → k ≤ D.card

variable {n k : ℕ} {e : Fin n → Fin n → Prop} {E X : Finset (Fin n)}

private lemma least {α : Type} (good : α → Prop) (cost : α → ℕ)
    (h : ∃ a, good a) : ∃ a, good a ∧ ∀ b, good b → cost a ≤ cost b := by
  have ex : ∃ m, ∃ a, good a ∧ cost a = m := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec ex
  exact ⟨a, ha, fun b hb => he.le.trans (Nat.find_min' ex ⟨b, hb, rfl⟩)⟩

private lemma misses (ht : IsTournament e) (U D : Finset (Fin n)) :
    (U.filter fun z => ∀ v ∈ D, e z v) = ∅ ↔ ∀ z ∈ U, z ∈ D ∨ ∃ v ∈ D, e v z := by
  rw [filter_eq_empty_iff]
  constructor
  · intro h z hz
    by_contra! hbad
    apply h hz
    intro v hv
    exact (ht.2 z v (by rintro rfl; exact hbad.1 hv)).mpr (hbad.2 v hv)
  · intro h z hz hall
    rcases h z hz with h' | ⟨v, hv, h'⟩
    · exact ht.1 z (hall z h')
    exact (ht.2 z v (by rintro rfl; exact ht.1 _ h')).mp (hall v hv) h'

/-- Reindex a tournament on an arbitrary finite set. -/
private lemma small {α : Type} (T : Finset α) (r : α → α → Prop)
    (hr : ∀ u, ¬ r u u) (ho : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (h : ∀ t : Fin T.card → Fin T.card → Prop, IsTournament t →
      ∃ D, Dominates t D ∧ D.card < k) :
    ∃ D ⊆ T, D.card < k ∧ ∀ u ∈ T, u ∈ D ∨ ∃ v ∈ D, r v u := by
  let l : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f : Fin T.card ↪ α := l.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨D, hD, hd⟩ := h (fun i j => r (f i) (f j))
    ⟨fun _ => hr _, fun _ _ hij => ho _ _ (f.injective.ne hij)⟩
  refine ⟨D.map f, ?_, by simpa using hd, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    exact (l i).property
  · intro u hu
    obtain ⟨i, hi⟩ := l.surjective ⟨u, hu⟩
    have he : f i = u := congrArg Subtype.val hi
    rw [← he]
    rcases hD i with hi' | ⟨j, hj, he'⟩
    · exact Or.inl (mem_map_of_mem f hi')
    exact Or.inr ⟨_, mem_map_of_mem f hj, he'⟩

/-- Test every assignment of old short dominating sets to two sides. -/
private lemma blockers (ht : IsTournament e) (hX : X ⊆ E)
    (hd : ∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D.card + 1 = k ∧ Disjoint D X)
    (hc : ∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) →
      F.card + 2 = k ∧ Disjoint F X)
    (hsmall : ∀ m < E.card + 3, ∀ t : Fin m → Fin m → Prop, IsTournament t →
      ∃ D, Dominates t D ∧ D.card < k)
    (A B : Finset (Fin n)) (ha : A ⊆ E \ X) (hb : B ⊆ E \ X)
    (hs : ∀ D ⊆ E, D.card + 1 = k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D ⊆ A ∨ D ⊆ B) :
    ∃ F ⊆ E \ X, F.card + 2 = k ∧ (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) ∧
      let P := (E \ X).filter fun z => ∀ v ∈ F, e z v
      P ⊆ A ∨ (P ⊆ B ∧ ¬ F ⊆ A) := by
  let f : Fin n ↪ Fin n ⊕ Bool := Function.Embedding.inl
  let a : Fin n ⊕ Bool := .inr true
  let b : Fin n ⊕ Bool := .inr false
  let S : Bool → Finset (Fin n) := fun i => if i then A else B
  let r : Fin n ⊕ Bool → Fin n ⊕ Bool → Prop
    | .inl u, .inl v => e u v
    | .inl u, .inr i => u ∉ S i
    | .inr i, .inl u => u ∈ S i
    | .inr i, .inr j => i = true ∧ j = false
  have rr : ∀ u, ¬ r u u := by
    rintro (u | i)
    · exact ht.1 u
    cases i <;> simp [r]
  have ro : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u) := by
    rintro (u | i) (v | j) h
    · exact ht.2 _ _ (fun huv => h (congrArg Sum.inl huv))
    · rfl
    · simp [r]
    cases i <;> cases j <;> simp [r] at h ⊢
  let T := insert a (insert b (E.map f))
  have ab : a ≠ b := by simp [a, b]
  have af : ∀ u, a ≠ f u := by intro u; simp [a, f]
  have bf : ∀ u, b ≠ f u := by intro u; simp [b, f]
  have ht' : T.card < E.card + 3 := by
    have h₁ := card_insert_le a (insert b (E.map f))
    have h₂ := card_insert_le b (E.map f)
    rw [card_map] at h₂
    dsimp [T]
    omega
  obtain ⟨D, sub, d, dom⟩ := small T r rr ro (hsmall _ ht')
  let F := E.filter fun u => f u ∈ D
  have s : F ⊆ E := filter_subset _ _
  have subF : F.map f ⊆ D := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    exact (mem_filter.mp hv).2
  have ca : a ∈ D → F.card + 1 ≤ D.card := by
    intro h
    have out : a ∉ F.map f := fun he =>
      let ⟨v, _, hv⟩ := mem_map.mp he
      af v hv.symm
    simpa only [card_insert_of_notMem out, card_map] using card_le_card (insert_subset h subF)
  have cb : b ∈ D → F.card + 1 ≤ D.card := by
    intro h
    have out : b ∉ F.map f := fun he =>
      let ⟨v, _, hv⟩ := mem_map.mp he
      bf v hv.symm
    simpa only [card_insert_of_notMem out, card_map] using card_le_card (insert_subset h subF)
  have view : ∀ u ∈ D, (u = a ∧ a ∈ D) ∨ (u = b ∧ b ∈ D) ∨ ∃ v ∈ F, u = f v := by
    intro u hu
    rcases mem_insert.mp (sub hu) with rfl | hin
    · exact Or.inl ⟨rfl, hu⟩
    rcases mem_insert.mp hin with rfl | hin'
    · exact Or.inr (Or.inl ⟨rfl, hu⟩)
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hin'
    exact Or.inr (Or.inr ⟨v, mem_filter.mpr ⟨hv, hu⟩, rfl⟩)
  have hit (z) (hz : z ∈ E) :
      (z ∈ F ∨ ∃ v ∈ F, e v z) ∨ (a ∈ D ∧ z ∈ A) ∨ (b ∈ D ∧ z ∈ B) := by
    rcases dom (f z) (mem_insert_of_mem (mem_insert_of_mem (mem_map_of_mem f hz))) with
      h | ⟨u, hu, hu'⟩
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hz, h⟩))
    rcases view u hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨v, hv, rfl⟩
    · exact Or.inr (Or.inl ⟨h, hu'⟩)
    · exact Or.inr (Or.inr ⟨h, hu'⟩)
    exact Or.inl (Or.inr ⟨v, hv, hu'⟩)
  have xcov : ∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z := by
    intro z hz
    rcases hit z (hX hz) with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact ((mem_sdiff.mp (ha h)).2 hz).elim
    exact ((mem_sdiff.mp (hb h)).2 hz).elim
  have outA (hn : a ∉ D) : ¬ F ⊆ A := by
    obtain ⟨u, hu, h⟩ := (dom a (mem_insert_self _ _)).resolve_left hn
    rcases view u hu with ⟨rfl, ha'⟩ | ⟨rfl, _⟩ | ⟨v, hv, rfl⟩
    · exact (hn ha').elim
    · exact (Bool.false_ne_true h.1).elim
    exact fun hs' => h (hs' hv)
  have le : F.card + 2 ≤ k := by
    by_cases h : a ∈ D
    · have := ca h; omega
    by_cases h' : b ∈ D
    · have := cb h'; omega
    have c : ∀ z ∈ E, z ∈ F ∨ ∃ v ∈ F, e v z := by
      intro z hz
      rcases hit z hz with he | he | he
      · exact he
      · exact (h he.1).elim
      exact (h' he.1).elim
    have flt : F.card < k := lt_of_le_of_lt (by simpa using card_le_card subF) d
    have fb := (hs F s (hd F s flt c).1 c).resolve_left (outA h)
    obtain ⟨u, hu, hu'⟩ := (dom b (mem_insert_of_mem (mem_insert_self _ _))).resolve_left h'
    rcases view u hu with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨v, hv, rfl⟩
    · exact (h hi).elim
    · exact (h' hi).elim
    exact (hu' (fb hv)).elim
  obtain ⟨size, dis⟩ := hc F s le xcov
  refine ⟨F, fun v hv => mem_sdiff.mpr ⟨s hv, disjoint_left.mp dis hv⟩, size, xcov, ?_⟩
  have pred (z) (hz : z ∈ E \ X) (h : ∀ v ∈ F, e z v) :
      (a ∈ D ∧ z ∈ A) ∨ (b ∈ D ∧ z ∈ B) := by
    apply (hit z (mem_sdiff.mp hz).1).resolve_left
    rintro (hz' | ⟨v, hv, hv'⟩)
    · exact ht.1 z (h z hz')
    exact (ht.2 _ _ (by rintro rfl; exact ht.1 _ hv')).mp (h v hv) hv'
  by_cases h : a ∈ D
  · have hn : b ∉ D := by
      intro hb'
      have out : b ∉ F.map f := by simp [f, b]
      have out' : a ∉ insert b (F.map f) := by simp [ab, f, a, b]
      have hle := card_le_card (insert_subset h (insert_subset hb' subF))
      rw [card_insert_of_notMem out', card_insert_of_notMem out, card_map] at hle
      omega
    left
    intro z hz
    obtain ⟨hz', hp⟩ := mem_filter.mp hz
    exact ((pred z hz' hp).resolve_right fun he => hn he.1).2
  right
  refine ⟨?_, outA h⟩
  intro z hz
  obtain ⟨hz', hp⟩ := mem_filter.mp hz
  exact ((pred z hz' hp).resolve_left fun he => h he.1).2

/-- At a minimum number of arcs from Y to X, reversing any one of
them must produce a new short dominating set. Its only gain is y. -/
private lemma arc (ht : IsTournament e) (hX : X ⊆ E)
    (hd : ∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D.card + 1 = k ∧ Disjoint D X)
    (hc : ∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) →
      F.card + 2 = k ∧ Disjoint F X)
    (hmin : ∀ t : Fin n → Fin n → Prop, IsTournament t →
      (∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, t v z) →
        D.card + 1 = k ∧ Disjoint D X) →
      (∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, t v z) →
        F.card + 2 = k ∧ Disjoint F X) →
      (((E \ X) ×ˢ X).filter fun a => e a.1 a.2).card ≤
        (((E \ X) ×ˢ X).filter fun a => t a.1 a.2).card)
    (y : Fin n) (hy : y ∈ E \ X) (x : Fin n) (hx : x ∈ X) (he : e y x) :
    ∃ D ⊆ E, x ∈ D ∧ D.card + 1 = k ∧
      (E.filter fun z => ∀ v ∈ D, e z v) = {y} := by
  have ny := (mem_sdiff.mp hy).2
  have xy : x ≠ y := by rintro rfl; exact ny hx
  let t := fun u v => if u = x ∧ v = y then True else if u = y ∧ v = x then False else e u v
  have tt : IsTournament t := by
    constructor
    · intro u
      have nn : ¬(u = x ∧ u = y) := fun h => xy (h.1.symm.trans h.2)
      simp [t, nn, ht.1]
    intro u v hne
    by_cases h : u = x ∧ v = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [t, hne, hne.symm]
    by_cases h' : u = y ∧ v = x
    · obtain ⟨rfl, rfl⟩ := h'
      simp [t, hne, hne.symm]
    have h₁ : ¬(v = x ∧ u = y) := fun hh => h' hh.symm
    have h₂ : ¬(v = y ∧ u = x) := fun hh => h hh.symm
    simpa only [t, if_neg h, if_neg h', if_neg h₁, if_neg h₂] using ht.2 u v hne
  have old {u v} (h : t u v) (h' : ¬ (u = x ∧ v = y)) : e u v := by
    dsimp [t] at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact h
  have oldX (D : Finset (Fin n)) (h : ∀ z ∈ X, z ∈ D ∨ ∃ v ∈ D, t v z) :
      ∀ z ∈ X, z ∈ D ∨ ∃ v ∈ D, e v z := by
    intro z hz
    rcases h z hz with h' | ⟨v, hv, h'⟩
    · exact Or.inl h'
    exact Or.inr ⟨v, hv, old h' (fun hzy => ny (hzy.2 ▸ hz))⟩
  let arcs := fun q : Fin n → Fin n → Prop => ((E \ X) ×ˢ X).filter fun a => q a.1 a.2
  have mem (q : Fin n → Fin n → Prop) (a : Fin n × Fin n) :
      a ∈ arcs q ↔ a ∈ (E \ X) ×ˢ X ∧ q a.1 a.2 := mem_filter
  have smaller : (arcs t).card < (arcs e).card := by
    apply card_lt_card
    constructor
    · intro a ha
      obtain ⟨hm, hh⟩ := (mem t a).mp ha
      exact mem_filter.mpr ⟨hm, old hh (fun h => ny (h.2 ▸ (mem_product.mp hm).2))⟩
    · intro h
      have p : (y,x) ∈ arcs e := mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, he⟩
      have bad := ((mem t _).mp (h p)).2
      simp [t, xy.symm] at bad
  have fails : ¬ ∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, t v z) →
      D.card + 1 = k ∧ Disjoint D X := by
    intro h
    exact smaller.not_ge (hmin t tt h fun F hF hf h' => hc F hF hf (oldX F h'))
  simp only [not_forall] at fails
  obtain ⟨D, hD, ds, cov, bad⟩ := fails
  have miss : (E.filter fun z => ∀ v ∈ D, e z v).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    exact fun h => bad (hd D hD ds ((misses ht E D).mp h))
  have ident : ∀ z ∈ E.filter fun z => ∀ v ∈ D, e z v, x ∈ D ∧ z = y := by
    intro z hz
    obtain ⟨hz', hall⟩ := mem_filter.mp hz
    rcases cov z hz' with h | ⟨v, hv, h⟩
    · exact (ht.1 z (hall z h)).elim
    by_cases h' : v = x ∧ z = y
    · exact ⟨h'.1 ▸ hv, h'.2⟩
    have hvz := old h h'
    exact ((ht.2 _ _ (by rintro rfl; exact ht.1 _ hvz)).mp (hall v hv) hvz).elim
  obtain ⟨z, hz⟩ := miss
  obtain ⟨hxD, rfl⟩ := ident z hz
  refine ⟨D, hD, hxD, ?_, ?_⟩
  · by_contra h
    have h' := oldX D fun u hu => cov u (hX hu)
    exact disjoint_left.mp (hc D hD (by omega) h').2 hxD hx
  · exact Subset.antisymm (fun u hu => mem_singleton.mpr (ident u hu).2)
      (singleton_subset_iff.mpr hz)

/-- Shrinking X by one vertex must invalidate the short-cover test.
The witness for this failure has exactly the threshold size. -/
private lemma isolate (ht : IsTournament e) (hX : X ⊆ E)
    (hc : ∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) →
      F.card + 2 = k ∧ Disjoint F X)
    (x : Fin n) (hx : x ∈ X)
    (bad : ¬ ∀ F ⊆ E, F.card + 2 ≤ k →
      (∀ z ∈ X.erase x, z ∈ F ∨ ∃ v ∈ F, e v z) →
        F.card + 2 = k ∧ Disjoint F (X.erase x)) :
    ∃ F ⊆ E, F.card + 2 = k ∧ ¬ Disjoint F X ∧
      (X.filter fun z => ∀ v ∈ F, e z v) = {x} := by
  simp only [not_forall] at bad
  obtain ⟨F, hF, hf, cov, fail⟩ := bad
  have eq : F.card + 2 = k := by
    by_contra h
    have hi := card_insert_le x F
    have h' := hc (insert x F) (insert_subset (hX hx) hF) (by omega) (by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl (mem_insert.mpr (Or.inl hzx))
      rcases cov z (mem_erase.mpr ⟨hzx,hz⟩) with hc' | ⟨v, hv, hv'⟩
      · exact Or.inl (mem_insert_of_mem hc')
      exact Or.inr ⟨v, mem_insert_of_mem hv, hv'⟩)
    exact disjoint_left.mp h'.2 (mem_insert_self _ _) hx
  have meet : ¬ Disjoint F X := fun h =>
    fail ⟨eq, Disjoint.mono_right (erase_subset _ _) h⟩
  refine ⟨F, hF, eq, meet, ?_⟩
  have non : (X.filter fun z => ∀ v ∈ F, e z v).Nonempty := by
    rw [nonempty_iff_ne_empty, ne_eq, misses ht]
    exact fun h => meet (hc F hF hf h).2
  have s : (X.filter fun z => ∀ v ∈ F, e z v) ⊆ {x} := by
    intro z hz
    obtain ⟨hz', hall⟩ := mem_filter.mp hz
    rw [mem_singleton]
    by_contra h
    rcases cov z (mem_erase.mpr ⟨h, hz'⟩) with hm | ⟨v, hv, hv'⟩
    · exact ht.1 z (hall z hm)
    exact (ht.2 _ _ (by rintro rfl; exact ht.1 _ hv')).mp (hall v hv) hv'
  obtain ⟨z, hz⟩ := non
  exact Subset.antisymm s (singleton_subset_iff.mpr ((mem_singleton.mp (s hz)) ▸ hz))

/-- If y loses to all of X, then deleting y preserves both cover tests.
For the first test, a small set avoiding X can be enlarged by one point
of X, unless it already has the required size. -/
private lemma active (ht : IsTournament e) (hX : X ⊆ E) (hne : X.Nonempty)
    (hd : ∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D.card + 1 = k ∧ Disjoint D X)
    (y : Fin n) (hy : y ∈ E \ X)
    (bad : ¬ ∀ D ⊆ E.erase y, D.card < k →
      (∀ z ∈ E.erase y, z ∈ D ∨ ∃ v ∈ D, e v z) →
        D.card + 1 = k ∧ Disjoint D X) : ∃ x ∈ X, e y x := by
  by_contra! h
  have win (x) (hx : x ∈ X) : e x y :=
    (ht.2 x y (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)).mpr (h x hx)
  apply bad
  intro D hD hd' cov
  have s := hD.trans (erase_subset _ _)
  by_cases dis : Disjoint D X
  · refine ⟨?_, dis⟩
    by_contra hsize
    obtain ⟨x, hx⟩ := hne
    have hi := card_insert_le x D
    have sub := insert_subset (hX hx) s
    have h' := hd _ sub (by omega) (by
      intro z hz
      by_cases hzy : z = y
      · subst z
        exact Or.inr ⟨x, mem_insert_self _ _, win x hx⟩
      rcases cov z (mem_erase.mpr ⟨hzy,hz⟩) with hm | ⟨v, hv, hv'⟩
      · exact Or.inl (mem_insert_of_mem hm)
      exact Or.inr ⟨v, mem_insert_of_mem hv, hv'⟩)
    exact disjoint_left.mp h'.2 (mem_insert_self _ _) hx
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp dis
  apply hd D s hd'
  intro z hz
  by_cases hzy : z = y
  · subst z
    exact Or.inr ⟨x, hx, win x hx'⟩
  exact cov z (mem_erase.mpr ⟨hzy,hz⟩)

/-- Inserting any one test point still fails to cover X, so the
predecessors of S inside X must dominate E. -/
private lemma local_count (ht : IsTournament e) (hX : X ⊆ E) (hne : X.Nonempty)
    (hd : ∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D.card + 1 = k ∧ Disjoint D X)
    (hc : ∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) →
      F.card + 2 = k ∧ Disjoint F X)
    (S : Finset (Fin n)) (hs : S ⊆ E) (hk : S.card + 3 ≤ k) (h : ¬ Disjoint S X) :
    k ≤ (X.filter fun z => ∀ v ∈ S, e z v).card := by
  let P := X.filter fun z => ∀ v ∈ S, e z v
  have cov (v) (hv : v ∈ E) : v ∈ P ∨ ∃ p ∈ P, e p v := by
    have hp : (X.filter fun z => ∀ u ∈ insert v S, e z u).Nonempty := by
      rw [nonempty_iff_ne_empty, ne_eq, misses ht]
      intro hw
      have hsize := card_insert_le v S
      exact h (Disjoint.mono_left (subset_insert _ _) (hc _ (insert_subset hv hs) (by omega) hw).2)
    obtain ⟨p, hp⟩ := hp
    obtain ⟨hx, he⟩ := mem_filter.mp hp
    exact Or.inr ⟨p, mem_filter.mpr ⟨hx, fun u hu => he u (mem_insert_of_mem hu)⟩,
      he v (mem_insert_self _ _)⟩
  by_contra! hlt
  have dis := (hd P ((filter_subset _ _).trans hX) hlt cov).2
  obtain ⟨x, hx⟩ := hne
  rcases cov x (hX hx) with hp | ⟨p, hp, _⟩
  · exact disjoint_left.mp dis hp hx
  exact disjoint_left.mp dis hp (mem_filter.mp hp).1

/-- The predecessors of *every* short cover cover X again. To force a
predecessor set inside the union of all short covers, take this union
as A and all of Y as B. -/
private lemma outside_count (count : H1) (hk : 6 ≤ k)
    (ht : IsTournament e) (hX : X ⊆ E)
    (hd : ∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D.card + 1 = k ∧ Disjoint D X)
    (hc : ∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) →
      F.card + 2 = k ∧ Disjoint F X)
    (hsmall : ∀ m < E.card + 3, ∀ t : Fin m → Fin m → Prop, IsTournament t →
      ∃ D, Dominates t D ∧ D.card < k) :
    5*(k-2) + 4 ≤ 2*(E \ X).card := by
  let Y := E \ X
  let P := fun F : Finset (Fin n) => Y.filter fun z => ∀ f ∈ F, e z f
  let 𝒞 := Y.powerset.filter fun F =>
    F.card + 2 = k ∧ ∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z
  have mem (F) : F ∈ 𝒞 ↔ F ⊆ Y ∧ F.card + 2 = k ∧ ∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z := by
    simp only [𝒞, mem_filter, mem_powerset]
  have sub : Y ⊆ E := sdiff_subset
  apply count n (k-2) (by omega) e ht Y 𝒞
  · intro F hF
    obtain ⟨s, f, _⟩ := (mem F).mp hF
    exact ⟨s, by omega⟩
  · intro F hF
    obtain ⟨s, f, cv⟩ := (mem F).mp hF
    have cov (x) (hx : x ∈ X) : x ∈ P F ∨ ∃ v ∈ P F, e v x := by
      have ex : (E.filter fun p => ∀ i ∈ insert x F, e p i).Nonempty := by
        rw [nonempty_iff_ne_empty, ne_eq, misses ht]
        intro h
        have c := card_insert_le x F
        have h' := hd _ (insert_subset (hX hx) (s.trans sub)) (by omega) h
        exact disjoint_left.mp h'.2 (mem_insert_self _ _) hx
      obtain ⟨p, hp⟩ := ex
      obtain ⟨hp', hall⟩ := mem_filter.mp hp
      have pred : ∀ v ∈ F, e p v := fun v hv => hall v (mem_insert_of_mem hv)
      have py : p ∈ Y := by
        apply mem_sdiff.mpr
        refine ⟨hp', ?_⟩
        intro h
        rcases cv p h with hin | ⟨v, hv, he⟩
        · exact ht.1 p (pred p hin)
        exact (ht.2 _ _ (by rintro rfl; exact ht.1 _ he)).mp (pred v hv) he
      exact Or.inr ⟨p, mem_filter.mpr ⟨py, pred⟩, hall x (mem_insert_self _ _)⟩
    have ps : P F ⊆ Y := filter_subset _ _
    change k - 2 ≤ (P F).card ∧ ((P F).card = k - 2 → P F ∈ 𝒞)
    constructor
    · by_contra! h
      have := (hc (P F) (ps.trans sub) (by omega) cov).1
      omega
    · intro he
      exact (mem _).mpr ⟨ps, by omega, cov⟩
  · let A := Y.filter fun p => ∃ G ∈ 𝒞, p ∈ G
    have hs (D : Finset (Fin n)) (s : D ⊆ E) (c : D.card + 1 = k)
        (cv : ∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) : D ⊆ A ∨ D ⊆ Y := by
      have dis := (hd D s (by omega) cv).2
      exact Or.inr fun d h => mem_sdiff.mpr ⟨s h, disjoint_left.mp dis h⟩
    obtain ⟨F, s, f, cv, h⟩ := blockers ht hX hd hc hsmall A Y
      (filter_subset _ _) Subset.rfl hs
    have hF := (mem F).mpr ⟨s, f, cv⟩
    have fa : F ⊆ A := fun i hi => mem_filter.mpr ⟨s hi, F, hF, hi⟩
    have pa : P F ⊆ A := h.resolve_right fun h' => h'.2 fa
    exact ⟨F, hF, fun p hp => (mem_filter.mp (pa hp)).2⟩

theorem main : H1 → H2 → OMA.R_mo_177894_R2_H1_R2.H2 := by
  rintro count ⟨K, gap⟩
  refine ⟨max K 6, ?_⟩
  intro k hk n t ht U V hV _lower _covers _inMinDom d₀ c₀ _witness
  have k6 : 6 ≤ k := le_trans (le_max_right _ _) hk
  -- The original cover tests alone suffice for the minimization.
  let good := fun (E X : Finset (Fin n)) (e : Fin n → Fin n → Prop) =>
    X ⊆ E ∧ IsTournament e ∧
    (∀ D ⊆ E, D.card < k → (∀ z ∈ E, z ∈ D ∨ ∃ v ∈ D, e v z) →
      D.card + 1 = k ∧ Disjoint D X) ∧
    (∀ F ⊆ E, F.card + 2 ≤ k → (∀ z ∈ X, z ∈ F ∨ ∃ v ∈ F, e v z) →
      F.card + 2 = k ∧ Disjoint F X)
  have start : good U V t := ⟨hV, ht, d₀, c₀⟩
  obtain ⟨E, hE, minE⟩ := least (fun W => ∃ Z q, good W Z q) Finset.card
    ⟨U, V, t, start⟩
  have bound := minE U ⟨V, t, start⟩
  obtain ⟨X, H, minX⟩ := least (fun Z => ∃ q, good E Z q) Finset.card hE
  let cost := fun q : Fin n → Fin n → Prop =>
    (((E \ X) ×ˢ X).filter fun a => q a.1 a.2).card
  obtain ⟨e, ⟨hX, he, hd, hc⟩, minArcs⟩ := least (good E X) cost H
  have ne : X.Nonempty := by
    by_contra! h
    have hh := (hc ∅ (empty_subset _) (by rw [card_empty]; omega) (by simp [h])).1
    simp only [card_empty] at hh
    omega
  have xcrit (x) (hx : x ∈ X) :
      ∃ F ⊆ E, F.card + 2 = k ∧ ¬ Disjoint F X ∧
        (X.filter fun z => ∀ v ∈ F, e z v) = {x} := by
    apply isolate he hX hc x hx
    intro hc'
    have good' : good E (X.erase x) e := by
      refine ⟨(erase_subset _ _).trans hX, he, ?_, hc'⟩
      intro D s l c
      obtain ⟨d, dis⟩ := hd D s l c
      exact ⟨d, Disjoint.mono_right (erase_subset _ _) dis⟩
    exact (card_erase_lt_of_mem hx).not_ge (minX _ ⟨e, good'⟩)
  let Y := E \ X
  have ycrit : ∀ y ∈ Y, ∃ x ∈ X, e y x := by
    intro y hy
    apply active he hX ne hd y hy
    intro hd'
    obtain ⟨hy', ny⟩ := mem_sdiff.mp hy
    have good' : good (E.erase y) X e := by
      refine ⟨?_, he, hd', ?_⟩
      · intro x hx
        exact mem_erase.mpr ⟨by rintro rfl; exact ny hx, hX hx⟩
      exact fun F s => hc F (s.trans (erase_subset _ _))
    exact (card_erase_lt_of_mem hy').not_ge (minE _ ⟨X, e, good'⟩)
  by_contra! h
  have sm : ∀ m < E.card + 3, ∀ r : Fin m → Fin m → Prop, IsTournament r →
      ∃ D, Dominates r D ∧ D.card < k := fun m hm => h m (by omega)
  have size := outside_count count k6 he hX hd hc sm
  have endgame := gap k (le_trans (le_max_left _ _) hk) n e he E X hX
    (fun D s l h' => hd D s l ((misses he E D).mp h'))
    (fun F s l h' => hc F s l ((misses he X F).mp h'))
    (local_count he hX ne hd hc) xcrit ycrit
    (arc he hX hd hc fun q hq dq cq => minArcs q ⟨hX, hq, dq, cq⟩) size
  have sol : ∃ m < E.card + 3, ∃ r : Fin m → Fin m → Prop,
      IsTournament r ∧ ∀ D, Dominates r D → k ≤ D.card := by
    apply endgame
    intro A ha B hb hsplit
    obtain ⟨F, fs, f, cv, obs⟩ := blockers he hX hd hc sm A B ha hb
      (fun D s l h' => hsplit D s l ((misses he E D).mpr h'))
    exact ⟨F, fs, f, (misses he X F).mpr cv, obs⟩
  obtain ⟨m, hm, r, hr, lower⟩ := sol
  obtain ⟨D, dom, lt⟩ := sm m hm r hr
  exact lt.not_ge (lower D dom)

end OMA.R_mo_177894_R2_H1_R2_H2_R1
