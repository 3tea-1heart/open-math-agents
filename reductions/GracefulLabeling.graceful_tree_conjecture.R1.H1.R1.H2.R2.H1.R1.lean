import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1

/-
# Exact Hall obstruction to simultaneous leaf reflections

Delete slot zero. If the remaining allowed slots admit a transversal, we can
shift down by one. Otherwise the old injection leaves a deficit of exactly
one on a set containing the zero vertex. The neighbourhood is then precisely
the old image of this set minus zero. This gives a closed obstruction, not
just a collision at the first parent. The criterion works for any number of
simultaneous moves. It does not assert that a successful reassignment must
preserve individual edge widths.
-/

open Finset SimpleGraph

/-- A boundary obstruction: every feasible zero leaf has its reflection above K.
The input is a labeling with a zero leaf, not a specified successful repair. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f ∧ ∃ u p, f u = 0 ∧ T.Adj u p ∧ ∀ y, T.Adj u y → y = p) →
    (∀ f, valid f → ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → K < 2 * f p) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- Interior obstruction: a closed set of at least two vertices traps the
reflection of zero. Every legal positive reflection stays inside this set. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → 2 * f p ≤ K →
    ∀ S : Finset V, u ∈ S → 2 ≤ S.card →
    (∀ x ∈ S, ∀ q, T.Adj x q → (∀ y, T.Adj x y → y = q) →
      ∀ n ∈ Icc 1 K, f x + n = 2 * f q → ∃ y ∈ S, f y = n) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- The exact obstruction for arbitrary finite menus containing every old
positive choice. No assumption on the size of a menu. -/
lemma trapped_iff {V : Type} (f : V → ℕ) (hi : Function.Injective f) (u : V) (hu : f u = 0)
    (t : V → Finset ℕ) (old : ∀ x, f x ≠ 0 → f x ∈ t x) :
    (¬ ∃ g, Function.Injective g ∧ ∀ x, g x ∈ t x) ↔
      ∃ S : Finset V, u ∈ S ∧ S.biUnion t = (S.image f).erase 0 := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · intro h
    push Not at h
    obtain ⟨S,hS⟩ := h
    have sub : (S.image f).erase 0 ⊆ S.biUnion t := by
      intro n hn
      obtain ⟨ne,mem⟩ := mem_erase.mp hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      exact mem_biUnion.mpr ⟨x,hx,old x ne⟩
    have card := card_le_card sub
    have hz : 0 ∈ S.image f := by
      by_contra no
      rw [erase_eq_of_notMem no, card_image_of_injective S hi] at card
      omega
    have huS : u ∈ S := by
      obtain ⟨x,hx,e⟩ := mem_image.mp hz
      exact hi (e.trans hu.symm) ▸ hx
    refine ⟨S,huS, (eq_of_subset_of_card_le sub ?_).symm⟩
    rw [card_erase_of_mem hz, card_image_of_injective S hi]
    omega
  · rintro ⟨S,hS,e⟩ h
    have w := h S
    have hz : 0 ∈ S.image f := mem_image.mpr ⟨u,hS,hu⟩
    have := card_pos.mpr ⟨u,hS⟩
    rw [e, card_erase_of_mem hz, card_image_of_injective S hi] at w
    omega

/-- In a non-star tree, the neighbour of a leaf cannot itself be a leaf. -/
lemma fixed_parent {V : Type} (T : SimpleGraph V) (tree : T.IsTree)
    (ns : ∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v)
    (x p : V) (hp : T.Adj x p) (only : ∀ y, T.Adj x y → y = p) :
    ¬ ∃ q, T.Adj p q ∧ ∀ y, T.Adj p y → y = q := by
  rintro ⟨q,_,one⟩
  obtain ⟨v,ne,notadj⟩ := ns x
  have step : ∀ a b, (a = x ∨ a = p) → T.Adj a b → b = x ∨ b = p := by
    rintro a b (rfl|rfl) h
    · exact Or.inr (only b h)
    · exact Or.inl ((one b h).trans (one x hp.symm).symm)
  have reach : Relation.ReflTransGen T.Adj x v :=
    (SimpleGraph.reachable_iff_reflTransGen x v).mp (tree.connected.preconnected x v)
  have inv : ∀ w, Relation.ReflTransGen T.Adj x w → w = x ∨ w = p := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | tail _ h ih => exact step _ _ ih h
  exact notadj ((inv v reach).resolve_left ne ▸ hp)

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2.H1 := by
  classical
  intro boundary trapped V _ _ T _ K tree size ns lo up f fi fb fc u _ p hu _ hp only _
  let valid := fun g : V → ℕ => Function.Injective g ∧ (∀ v, g v ≤ K) ∧
    ∀ d ∈ Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d
  by_cases high : ∀ g, valid g → ∀ a b, g a = 0 → T.Adj a b →
      (∀ y, T.Adj a y → y = b) → K < 2 * g b
  · exact boundary T K tree size ns lo up ⟨f,⟨fi,fb,fc⟩,u,p,hu,hp,only⟩ high
  push Not at high
  obtain ⟨g,⟨gi,gb,gc⟩,a,b,ha,hab,one,low⟩ := high
  let t := fun x => (Icc 1 K).filter fun n => n = g x ∨
    ∃ q, T.Adj x q ∧ (∀ y, T.Adj x y → y = q) ∧ g x + n = 2 * g q
  have old : ∀ x, g x ≠ 0 → g x ∈ t x := fun x ne =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,gb x⟩,Or.inl rfl⟩
  by_cases ok : ∃ h, Function.Injective h ∧ ∀ x, h x ∈ t x
  · obtain ⟨h,hi,hm⟩ := ok
    have dist : ∀ x y, T.Adj x y → Nat.dist (h x) (h y) = Nat.dist (g x) (g y) := by
      intro x y xy
      rcases (mem_filter.mp (hm x)).2 with ex | ⟨q,hq,uniq,eq⟩
      · rcases (mem_filter.mp (hm y)).2 with ey | ⟨q,_,uniq,eq⟩
        · rw [ex,ey]
        · rw [← uniq x xy.symm] at eq
          unfold Nat.dist
          omega
      · have ey : h y = g y := by
          rcases (mem_filter.mp (hm y)).2 with ey | ⟨r,hr,ur,_⟩
          · exact ey
          · exact False.elim (fixed_parent T tree ns x y xy
              (fun z hz => (uniq z hz).trans (uniq y xy).symm) ⟨r,hr,ur⟩)
        rw [← uniq y xy] at eq
        unfold Nat.dist
        omega
    apply OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2.shift T h hi
      (fun x => (mem_Icc.mp (mem_filter.mp (hm x)).1).2)
      (fun x => (mem_Icc.mp (mem_filter.mp (hm x)).1).1)
    intro d hd
    obtain ⟨x,y,xy,e⟩ := gc d hd
    exact ⟨x,y,xy,(dist x y xy).trans e⟩
  · obtain ⟨S,mem,eq⟩ := (trapped_iff g gi a ha t old).mp ok
    have closed : ∀ x ∈ S, ∀ q, T.Adj x q → (∀ y, T.Adj x y → y = q) →
        ∀ n ∈ Icc 1 K, g x + n = 2 * g q → ∃ y ∈ S, g y = n := by
      intro x hx q hq uniq n hn e
      have hit : n ∈ S.biUnion t := mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨hn,Or.inr ⟨q,hq,uniq,e⟩⟩⟩
      rw [eq] at hit
      exact mem_image.mp (mem_erase.mp hit).2
    have nz : g b ≠ 0 := fun e => hab.ne (gi (ha.trans e.symm))
    obtain ⟨y,hy,ey⟩ := closed a mem b hab one (2*g b) (mem_Icc.mpr ⟨by omega,low⟩) (by omega)
    have ne : a ≠ y := by intro e; subst y; omega
    exact trapped T K tree size ns lo up g gi gb gc a b ha hab one low S mem
      (Finset.one_lt_card.mpr ⟨a,mem,y,hy,ne⟩) closed

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1
