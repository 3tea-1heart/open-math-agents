import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
Every finite nonempty 10-regular simple graph admits a decomposition into six linear forests.

Guldan (1986) is reported to have settled the degree-ten case. We have not seen the text.
This proof was written by AI models GPT-6.3 Astra and Claude Opus 5.6.
We claim no novelty for the result or the method.

In each connected component, alternate two colours along an Euler tour. Each vertex has
five edges of each colour, except that the starting vertex has six of the first colour
and four of the second when the tour has odd length.

For the second colour, join copies along cube edges to obtain a 5-regular graph, apply
`five_regular`, and restrict the three forests to one copy. For the first colour, work
component by component. The 5-regular case again follows from `five_regular`.

In a component with one vertex of degree six and all others of degree five, start from
an optimal path cover. Adjust the forest if needed to make the exceptional vertex internal.
In the remaining graph all degrees are three or four. There is a vertex incident to
every edge between vertices of degree four. The proof of `star_two` decomposes this
remainder into two linear forests. It uses stars with three leaves, allowing two stars
to share one leaf, and a two-colouring of the edges left after removing the stars.
-/

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph

variable {V : Type} [Fintype V]

noncomputable def d (F : SimpleGraph V) (x : V) : ℕ := (F.neighborSet x).ncard

/-- `G` is the edge-disjoint union of the linear forests `A` and `B`. -/
def Dec (G A B : SimpleGraph V) : Prop :=
  IsLinearForest A ∧ IsLinearForest B ∧ (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧
    ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Dec.symm {G A B : SimpleGraph V} (h : Dec G A B) : Dec G B A :=
  ⟨h.2.1, h.1, fun x y b a => h.2.2.1 x y a b, fun x y => (h.2.2.2 x y).trans or_comm⟩

theorem d_mono {F K : SimpleGraph V} (h : F ≤ K) (x : V) : d F x ≤ d K x :=
  Set.ncard_le_ncard (fun _ hy => h hy) (Set.toFinite _)

theorem d_congr {F K : SimpleGraph V} {x : V} (h : ∀ y, F.Adj x y ↔ K.Adj x y) : d F x = d K x :=
  congrArg Set.ncard (Set.ext h)

theorem d_pos {F : SimpleGraph V} {x y : V} (h : F.Adj x y) : 1 ≤ d F x :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨y, h⟩

theorem exists_adj {F : SimpleGraph V} {x : V} (h : 1 ≤ d F x) : ∃ y, F.Adj x y :=
  (Set.ncard_pos (Set.toFinite _)).1 h

theorem eq_of_d_le_one {F : SimpleGraph V} {x a b : V} (h : d F x ≤ 1) (ha : F.Adj x a)
    (hb : F.Adj x b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).1 h a ha b hb

theorem eq_of_d_le_two {F : SimpleGraph V} {x s a b : V} (h : d F x ≤ 2) (hs : F.Adj x s)
    (ha : F.Adj x a) (hb : F.Adj x b) (sa : a ≠ s) (sb : b ≠ s) : a = b := by
  classical
  by_contra ab
  have : ({s, a, b} : Set V).ncard ≤ d F x :=
    Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨s, a, b, sa.symm, sb.symm, ab, rfl⟩] at this
  omega

theorem edge_iff {a b x y : V} (ab : a ≠ b) :
    (edge a b).Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [edge_adj]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab
    · exact ab.symm

theorem d_sup_le (F : SimpleGraph V) {a b : V} (ab : a ≠ b) (x : V) :
    d (F ⊔ edge a b) x ≤ d F x + 1 := by
  by_cases xa : x = a
  · subst xa
    refine (Set.ncard_le_ncard (t := insert b (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact Or.inl h.2
      · exact absurd h.1 ab
  · refine (Set.ncard_le_ncard (t := insert a (F.neighborSet x)) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _)
    intro y hy
    rcases hy with h | h
    · exact Or.inr h
    · rcases (edge_iff ab).1 h with h | h
      · exact absurd h.1 xa
      · exact Or.inl h.2

theorem d_sup_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F ⊔ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sup_adj, edge_iff ab]
  tauto

theorem d_sdiff_of_ne (F : SimpleGraph V) {a b x : V} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    d (F \ edge a b) x = d F x := by
  refine d_congr fun y => ?_
  rw [sdiff_adj, edge_iff ab]
  tauto

theorem d_sdiff_left {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) a + 1 = d F a := by
  have e : (F \ edge a b).neighborSet a = F.neighborSet a \ {b} := by
    ext y
    change (F \ edge a b).Adj a y ↔ F.Adj a y ∧ ¬ y = b
    rw [sdiff_adj, edge_iff h.ne]
    have := h.ne
    tauto
  unfold d
  rw [e]
  exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)

theorem edge_swap (a b : V) : edge a b = edge b a := by
  ext x y
  rw [edge_adj, edge_adj]
  tauto

theorem d_sdiff_right {F : SimpleGraph V} {a b : V} (h : F.Adj a b) :
    d (F \ edge a b) b + 1 = d F b := by
  rw [edge_swap]
  exact d_sdiff_left h.symm

theorem Dec.d_add {G A B : SimpleGraph V} (h : Dec G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2.2.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.2.2.1 x)

theorem lf_anti {F K : SimpleGraph V} (h : F ≤ K) (hK : IsLinearForest K) : IsLinearForest F :=
  ⟨hK.1.anti h, fun v => (d_mono h v).trans (hK.2 v)⟩

theorem lf_sup {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (hF : IsLinearForest F)
    (ha : d F a ≤ 1) (hb : d F b ≤ 1) (hr : ¬ F.Reachable a b) :
    IsLinearForest (F ⊔ edge a b) := by
  refine ⟨hF.1.sup_edge_of_not_reachable hr, fun x => ?_⟩
  change d (F ⊔ edge a b) x ≤ 2
  by_cases xa : x = a
  · subst xa
    have := d_sup_le F ab x
    omega
  by_cases xb : x = b
  · subst xb
    have := d_sup_le F ab x
    omega
  rw [d_sup_of_ne F ab xa xb]
  exact hF.2 x

theorem reach_pos {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : F.Reachable a b) :
    1 ≤ d F a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl ab
  | cons h _ => exact d_pos h

/-- In a graph with all degrees at most two, two paths that leave `w` without using its neighbour
`s` and stop at vertices with at most one neighbour stop at the same vertex. -/
theorem ends_aux {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {w v : V} (p : F.Walk w v) :
    ∀ {x s : V} (q : F.Walk w x), p.IsPath → q.IsPath → F.Adj w s → s ∉ p.support →
      s ∉ q.support → d F v ≤ 1 → d F x ≤ 1 → v = x := by
  induction p with
  | nil =>
    intro x s q _ _ ws _ sq hv _
    cases q with
    | nil => rfl
    | cons h q =>
      refine absurd ?_ sq
      rw [eq_of_d_le_one hv ws h]
      simp
  | cons h p ih =>
    intro x s q hp hq ws sp sq hv hx
    cases q with
    | nil =>
      refine absurd ?_ sp
      rw [eq_of_d_le_one hx ws h]
      simp
    | cons h' q =>
      rw [Walk.cons_isPath_iff] at hp hq
      rw [Walk.support_cons, List.mem_cons, not_or] at sp sq
      have e := eq_of_d_le_two (two _) ws h h'
        (fun e => sp.2 (e ▸ p.start_mem_support)) (fun e => sq.2 (e ▸ q.start_mem_support))
      subst e
      exact ih q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/-- A component of a linear forest does not have three ends. -/
theorem ends {F : SimpleGraph V} (two : ∀ x, d F x ≤ 2) {u v x : V} (hu : d F u ≤ 1)
    (hv : d F v ≤ 1) (hx : d F x ≤ 1) (uv : u ≠ v) (ux : u ≠ x) (rv : F.Reachable u v)
    (rx : F.Reachable u x) : v = x := by
  obtain ⟨p, hp⟩ := rv.exists_isPath
  obtain ⟨q, hq⟩ := rx.exists_isPath
  cases p with
  | nil => exact absurd rfl uv
  | cons h p =>
    cases q with
    | nil => exact absurd rfl ux
    | cons h' q =>
      have e := eq_of_d_le_one hu h h'
      subst e
      rw [Walk.cons_isPath_iff] at hp hq
      exact ends_aux two p q hp.1 hq.1 h.symm hp.2 hq.2 hv hx

/- Splitting a graph with even degrees -/

noncomputable def alt {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → SimpleGraph V × SimpleGraph V
  | _, _, .nil => (⊥, ⊥)
  | _, _, .cons (u := u) (v := w) _ p => (edge u w ⊔ (alt p).2, (alt p).1)

theorem alt_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x y : V) :
    ((alt p).1.Adj x y ∨ (alt p).2.Adj x y) ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons, ← ih, Sym2.eq_iff, ← edge_iff h.ne]
    simp only [alt, sup_adj]
    tauto

theorem alt_disj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    ∀ x y, (alt p).1.Adj x y → ¬ (alt p).2.Adj x y := by
  induction p with
  | nil => intro x y h; exact h.elim
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    intro x y h1 h2
    simp only [alt, sup_adj] at h1 h2
    rcases h1 with h1 | h1
    · refine hp.2 ?_
      have k := (alt_adj p x y).1 (Or.inl h2)
      rwa [Sym2.eq_iff.2 ((edge_iff h.ne).1 h1)] at k
    · exact ih hp.1 x y h2 h1

open Classical in
theorem d_new (K : SimpleGraph V) {a b : V} (ab : a ≠ b) (h : ¬ K.Adj a b) (x : V) :
    (d (edge a b ⊔ K) x : ℤ) = d K x + (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  have q : (edge a b ⊔ K) \ edge a b = K := by
    ext s t
    rw [sdiff_adj, sup_adj]
    have : K.Adj s t → ¬ (edge a b).Adj s t := by
      rw [edge_iff ab]
      rintro k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h k
      · exact h k.symm
    tauto
  have m : (edge a b ⊔ K).Adj a b := Or.inl ((edge_iff ab).2 (Or.inl ⟨rfl, rfl⟩))
  have l := d_sdiff_left m
  have r := d_sdiff_right m
  rw [q] at l r
  by_cases xa : x = a
  · subst xa
    rw [if_pos rfl, if_neg ab]
    omega
  by_cases xb : x = b
  · subst xb
    rw [if_neg xa, if_pos rfl]
    omega
  have o := d_sdiff_of_ne (edge a b ⊔ K) ab xa xb
  rw [q] at o
  rw [if_neg xa, if_neg xb]
  omega

open Classical in
theorem alt_count {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    (d (alt p).1 x : ℤ) - d (alt p).2 x =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) * (-1) ^ p.length := by
  induction p with
  | nil => simp [alt]
  | cons h p ih =>
    rw [Walk.isTrail_cons] at hp
    have i := ih hp.1
    have n := d_new (alt p).2 h.ne (fun k => hp.2 ((alt_adj p _ _).1 (Or.inr k))) x
    simp only [alt, Walk.length_cons, pow_succ]
    rw [n]
    linarith

/-- `G` is the edge-disjoint union of `A` and `B`. -/
def Par (G A B : SimpleGraph V) : Prop :=
  (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧ ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y

theorem Par.d_add {G A B : SimpleGraph V} (h : Par G A B) (x : V) : d A x + d B x = d G x := by
  have e : G.neighborSet x = A.neighborSet x ∪ B.neighborSet x := Set.ext (h.2 x)
  unfold d
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 (h.1 x)

/-- A graph with even degrees and at least one edge has a closed trail, not empty, that uses every
edge at each of its vertices. -/
theorem long_trail (G : SimpleGraph V) (ev : ∀ x, Even (d G x)) (ne : ∃ v u, G.Adj v u) :
    ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ p.edges ≠ [] ∧
      ∀ x ∈ p.support, ∀ y, G.Adj x y → s(x, y) ∈ p.edges := by
  classical
  let N : Set ℕ := {n | ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n}
  have bd : BddAbove N := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro _ ⟨u, v, p, hp, rfl⟩
    exact hp.length_le_card_edgeFinset
  obtain ⟨a, b, ab⟩ := ne
  have one : 1 ∈ N := ⟨a, b, .cons ab .nil, by simp [Walk.isTrail_cons], rfl⟩
  obtain ⟨u, v, p, hp, hl⟩ := Nat.sSup_mem ⟨1, one⟩ bd
  have pos : 1 ≤ p.length := hl ▸ le_csSup bd one
  have mx : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length ≤ p.length :=
    fun q hq => hl ▸ le_csSup bd ⟨_, _, q, hq, rfl⟩
  -- a trail of this length uses every edge at its first vertex
  have full : ∀ {s t : V} (q : G.Walk s t), q.IsTrail → q.length = p.length →
      ∀ y, G.Adj s y → s(s, y) ∈ q.edges := by
    intro s t q hq hql y sy
    by_contra h
    have := mx (.cons sy.symm q) ((Walk.isTrail_cons _ _).2 ⟨hq, by rwa [Sym2.eq_swap]⟩)
    rw [Walk.length_cons] at this
    omega
  have uv : u = v := by
    by_contra uv
    have c := alt_count p hp u
    rw [if_pos rfl, if_neg uv] at c
    have s : d (alt p).1 u + d (alt p).2 u = d G u := by
      have e : G.neighborSet u = (alt p).1.neighborSet u ∪ (alt p).2.neighborSet u := by
        ext y
        refine Iff.trans ⟨fun h => full p hp rfl y h, fun h => p.adj_of_mem_edges h⟩
          (alt_adj p u y).symm
      unfold d
      rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
      exact Set.disjoint_left.2 (alt_disj p hp u)
    obtain ⟨k, hk⟩ := ev u
    omega
  subst uv
  refine ⟨u, p, hp, ?_, ?_⟩
  · intro h
    have := p.length_edges
    rw [h] at this
    simp at this
    omega
  · intro x hx y xy
    have := full (p.rotate x hx) (hp.rotate hx) (p.length_rotate x hx) y xy
    exact (p.rotate_edges x hx).mem_iff.1 this

theorem reach_stay {G K : SimpleGraph V} (S : Set V) (cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S))
    (gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y) {x y : V} (p : G.Walk x y) :
    (x ∈ S ↔ y ∈ S) ∧ (x ∉ S → K.Reachable x y) := by
  induction p with
  | nil => exact ⟨Iff.rfl, fun _ => Reachable.refl _⟩
  | cons h p ih =>
    have c := cl _ _ h
    exact ⟨c.trans ih.1, fun hx => (gk _ _ hx h).reachable.trans (ih.2 fun k => hx (c.2 k))⟩

/-- If all degrees are even and `T` meets the component of every closed walk of odd length, then the
edges can be coloured with two colours such that the unbalanced vertices lie in `T`, at most one in
each component. -/
theorem splitT (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ x, Even (d G x)) →
    ∀ T : Set V, (∀ (u : V) (p : G.Walk u u), Odd p.length → ∃ w ∈ T, G.Reachable u w) →
    ∃ A B, Par G A B ∧ (∀ x, d A x ≠ d B x → x ∈ T) ∧
      (∀ x y, G.Reachable x y → d A x ≠ d B x → d A y ≠ d B y → x = y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn ev T hT
  by_cases ne : ∃ v u, G.Adj v u
  swap
  · refine ⟨⊥, ⊥, ⟨fun _ _ h => h.elim, fun x y => ?_⟩, fun x h => absurd rfl h,
      fun x y _ h => absurd rfl h⟩
    simp only [bot_adj, or_self, iff_false]
    exact fun a => ne ⟨x, y, a⟩
  obtain ⟨u₀, p₀, hp₀, pne, all⟩ := long_trail G ev ne
  let S : Set V := {x | x ∈ p₀.support}
  have cl' : ∀ x y, G.Adj x y → x ∈ S → y ∈ S :=
    fun x y h hx => p₀.snd_mem_support_of_mem_edges (all x hx y h)
  have cl : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S) := fun x y h => ⟨cl' x y h, cl' y x h.symm⟩
  -- start the trail at a vertex of `T` if its length is odd
  obtain ⟨u, p, hp, pe, pT⟩ : ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧
      (∀ e, e ∈ p.edges ↔ e ∈ p₀.edges) ∧ (Odd p.length → u ∈ T) := by
    classical
    by_cases o : Odd p₀.length
    · obtain ⟨w, wT, r⟩ := hT u₀ p₀ o
      obtain ⟨q⟩ := r
      have hw : w ∈ p₀.support :=
        (reach_stay (K := G) S cl (fun _ _ _ h => h) q).1.1 p₀.start_mem_support
      exact ⟨w, p₀.rotate w hw, hp₀.rotate hw, fun e => (p₀.rotate_edges w hw).mem_iff,
        fun _ => wT⟩
    · exact ⟨u₀, p₀, hp₀, fun _ => Iff.rfl, fun h => absurd h o⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (alt p).1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (alt p).2 := ⟨_, rfl⟩
  have PQ : ∀ x y, (P.Adj x y ∨ Q.Adj x y) ↔ s(x, y) ∈ p₀.edges := by
    intro x y
    rw [← pe]
    subst hP hQ
    exact alt_adj p x y
  have dis : ∀ x y, P.Adj x y → ¬ Q.Adj x y := by
    subst hP hQ; exact alt_disj p hp
  have im : ∀ x, d P x ≠ d Q x → x = u ∧ x ∈ T := by
    intro x hx
    have c := alt_count p hp x
    rw [← hP, ← hQ] at c
    by_cases xu : x = u
    · refine ⟨xu, ?_⟩
      rw [xu]
      apply pT
      by_contra o
      rw [Nat.not_odd_iff_even] at o
      rw [if_pos xu, o.neg_one_pow] at c
      omega
    · rw [if_neg xu] at c
      omega
  have sup : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → x ∈ S :=
    fun x y h => p₀.fst_mem_support_of_mem_edges ((PQ x y).1 h)
  have leG : ∀ x y, (P.Adj x y ∨ Q.Adj x y) → G.Adj x y :=
    fun x y h => p₀.adj_of_mem_edges ((PQ x y).1 h)
  let K := G \ (P ⊔ Q)
  have KS : ∀ x y, K.Adj x y → x ∉ S := fun x y h hx => h.2 ((PQ x y).2 (all x hx y h.1))
  have gk : ∀ x y, x ∉ S → G.Adj x y → K.Adj x y := fun x y hx h => ⟨h, fun k => hx (sup x y k)⟩
  have lt : K < G := by
    refine lt_of_le_of_ne sdiff_le fun e => ?_
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ pne
    induction f using Sym2.ind with
    | _ x y =>
      have k : K.Adj x y := e.symm ▸ p₀.adj_of_mem_edges hf
      exact k.2 ((PQ x y).2 hf)
  have evK : ∀ x, Even (d K x) := by
    intro x
    by_cases hx : x ∈ S
    · have : d K x = 0 := by
        by_contra h
        obtain ⟨y, hy⟩ := exists_adj (Nat.one_le_iff_ne_zero.2 h)
        exact KS x y hy hx
      rw [this]
      exact Even.zero
    · have e : d K x = d G x := d_congr fun y => ⟨fun h => h.1, gk x y hx⟩
      rw [e]
      exact ev x
  have hTK : ∀ (v : V) (q : K.Walk v v), Odd q.length → ∃ w ∈ T, K.Reachable v w := by
    intro v q hq
    obtain ⟨w, wT, ⟨r⟩⟩ := hT v (q.mapLe lt.le) (by rwa [Walk.length_mapLe])
    refine ⟨w, wT, (reach_stay S cl gk r).2 ?_⟩
    cases q with
    | nil => exact absurd hq (by simp)
    | cons h _ => exact KS _ _ h
  obtain ⟨A, B, par, iT, iu⟩ :=
    ih _ (hn ▸ Set.ncard_lt_ncard (edgeSet_strict_mono lt) (Set.toFinite _)) K rfl evK T hTK
  have AS : ∀ x y, A.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inl h))
  have BS : ∀ x y, B.Adj x y → x ∉ S := fun x y h => KS x y ((par.2 x y).2 (Or.inr h))
  have dAi : ∀ x ∈ S, d (P ⊔ A) x = d P x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => AS x y k hx, Or.inl⟩
  have dBi : ∀ x ∈ S, d (Q ⊔ B) x = d Q x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_right fun k => BS x y k hx, Or.inl⟩
  have dAo : ∀ x ∉ S, d (P ⊔ A) x = d A x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inl k)), Or.inr⟩
  have dBo : ∀ x ∉ S, d (Q ⊔ B) x = d B x := fun x hx => d_congr fun y =>
    ⟨fun h => h.resolve_left fun k => hx (sup x y (Or.inr k)), Or.inr⟩
  refine ⟨P ⊔ A, Q ⊔ B, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro x y (h | h) (k | k)
    · exact dis x y h k
    · exact BS x y k (sup x y (Or.inl h))
    · exact AS x y h (sup x y (Or.inr k))
    · exact par.1 x y h k
  · intro x y
    have k1 := par.2 x y
    have k2 := leG x y
    have k3 : K.Adj x y ↔ G.Adj x y ∧ ¬ (P.Adj x y ∨ Q.Adj x y) := Iff.rfl
    rw [sup_adj, sup_adj]
    tauto
  · intro x h
    by_cases hx : x ∈ S
    · rw [dAi x hx, dBi x hx] at h
      exact (im x h).2
    · rw [dAo x hx, dBo x hx] at h
      exact iT x h
  · rintro x y ⟨q⟩ h1 h2
    have r := reach_stay S cl gk q
    by_cases hx : x ∈ S
    · have hy := r.1.1 hx
      rw [dAi x hx, dBi x hx] at h1
      rw [dAi y hy, dBi y hy] at h2
      exact (im x h1).1.trans (im y h2).1.symm
    · have hy : y ∉ S := fun k => hx (r.1.2 k)
      rw [dAo x hx, dBo x hx] at h1
      rw [dAo y hy, dBo y hy] at h2
      exact iu x y (r.2 hx) h1 h2

omit [Fintype V] in
theorem walk_parity {G : SimpleGraph V} (c : V → Prop) {u v : V} (p : G.Walk u v) :
    (∀ x y, G.Reachable u x → G.Adj x y → (c x ↔ ¬ c y)) → (Even p.length ↔ (c u ↔ c v)) := by
  induction p with
  | nil => intro _; simp
  | cons h p ih =>
    intro hc
    have i := ih fun x y r a => hc x y (h.reachable.trans r) a
    have j := hc _ _ (Reachable.refl _) h
    rw [Walk.length_cons, Nat.even_add_one, i]
    tauto

theorem two_le_d {F : SimpleGraph V} {v x y : V} (xy : x ≠ y) (hx : F.Adj v x)
    (hy : F.Adj v y) : 2 ≤ d F v := by
  by_contra h
  exact xy (eq_of_d_le_one (by omega) hx hy)

omit [Fintype V] in
theorem Par.symm {G A B : SimpleGraph V} (h : Par G A B) : Par G B A :=
  ⟨fun x y b a => h.1 x y a b, fun x y => (h.2 x y).trans or_comm⟩

omit [Fintype V] in
theorem Par.left {G A B : SimpleGraph V} (h : Par G A B) : A ≤ G :=
  fun x y a => (h.2 x y).2 (Or.inl a)

omit [Fintype V] in
theorem Par.right {G A B : SimpleGraph V} (h : Par G A B) : B ≤ G :=
  fun x y a => (h.2 x y).2 (Or.inr a)

/-- Every vertex of a cycle has two neighbours along the cycle. -/
theorem cycle_two {F : SimpleGraph V} {u : V} {c : F.Walk u u} (hc : c.IsCycle) {x : V}
    (hx : x ∈ c.support) : ∃ y z, y ≠ z ∧ s(x, y) ∈ c.edges ∧ s(x, z) ∈ c.edges := by
  have h := hc.ncard_neighborSet_toSubgraph_eq_two hx
  obtain ⟨y, z, yz, e⟩ := Set.ncard_eq_two.1 h
  have hy : y ∈ c.toSubgraph.neighborSet x := by rw [e]; simp
  have hz : z ∈ c.toSubgraph.neighborSet x := by rw [e]; simp
  exact ⟨y, z, yz, Walk.adj_toSubgraph_iff_mem_edges.1 hy, Walk.adj_toSubgraph_iff_mem_edges.1 hz⟩

noncomputable def rho (F : SimpleGraph V) : ℕ := {q : V × V | F.Reachable q.1 q.2}.ncard

theorem rho_lt {F : SimpleGraph V} {a b : V} (ab : a ≠ b) (h : ¬ F.Reachable a b) :
    rho F < rho (F ⊔ edge a b) := by
  refine Set.ncard_lt_ncard ⟨fun q (hq : F.Reachable _ _) => hq.mono le_sup_left, fun k => h ?_⟩
    (Set.toFinite _)
  have : (F ⊔ edge a b).Adj a b := Or.inr ((edge_iff ab).2 (Or.inl ⟨rfl, rfl⟩))
  exact k (show (a, b) ∈ {q : V × V | (F ⊔ edge a b).Reachable q.1 q.2} from this.reachable)

theorem rho_del {F : SimpleGraph V} {u a b : V} {c : F.Walk u u} (hc : c.IsCycle)
    (h : s(a, b) ∈ c.edges) : rho F ≤ rho (F \ edge a b) := by
  have ab := c.adj_of_mem_edges h
  have r : (F \ edge a b).Reachable a b := by
    by_contra k
    have br : F.IsBridge s(a, b) := by
      rw [isBridge_iff]
      intro r
      refine k (r.mono ?_)
      intro x y hxy
      rw [deleteEdges_adj] at hxy
      refine ⟨hxy.1, fun e => hxy.2 ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      exact (edge_iff ab.ne).1 e
    exact (isBridge_iff_forall_cycle_notMem ab).1 br c hc h
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro ⟨x, y⟩ ⟨p⟩
  change (F \ edge a b).Reachable x y
  change F.Walk x y at p
  induction p with
  | nil => exact Reachable.refl _
  | @cons x z y hxz _ ih =>
    refine Reachable.trans ?_ ih
    by_cases e : (edge a b).Adj x z
    · rcases (edge_iff ab.ne).1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r
      · exact r.symm
    · exact Adj.reachable ⟨hxz, e⟩

/- Stars and the two copies of a vertex -/

section Star
variable (G : SimpleGraph V) (f : V → Option V)

def J : SimpleGraph V where
  Adj u v := G.Adj u v ∧ f u ≠ some v ∧ f v ≠ some u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- `f x = some s` means that `x` is a leaf of the star with centre `s`: every leaf has degree
three, every centre has degree four and exactly three leaves, and leaves are adjacent to their
centre. -/
def Fam : Prop :=
  (∀ x s, f x = some s → d G x = 3 ∧ d G s = 4 ∧ G.Adj x s) ∧
    ∀ x s, f x = some s → {y | f y = some s}.ncard = 3

def Big (x : V) : Prop := d G x = 3 ∧ f x = none

def Two (s : V) : Prop :=
  d G s = 4 ∧ (∀ x, f x ≠ some s) ∧ {x | G.Adj s x ∧ Big G f x}.ncard = 2

open Classical in
noncomputable def side (u v : V) : Bool := decide (Two G f u ∧ ¬ Big G f v)

def Node : SimpleGraph (V × Bool) where
  Adj p q := (J G f).Adj p.1 q.1 ∧ p.2 = side G f p.1 q.1 ∧ q.2 = side G f q.1 p.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun p h => (J G f).loopless.irrefl p.1 h.1⟩

noncomputable def hd (F : SimpleGraph V) (v : V) (i : Bool) : ℕ :=
  {y | F.Adj v y ∧ side G f v y = i}.ncard

structure Cfg : Prop where
  deg : ∀ v, d G v = 3 ∨ d G v = 4
  ind : ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 → (∃ x, f x = some u) ∨ ∃ x, f x = some v
  fam : Fam G f
  mx : ∀ s, d G s = 4 → (∀ x, f x ≠ some s) → {x | G.Adj s x ∧ Big G f x}.ncard ≤ 2

variable {G f}

theorem hd_congr {F K : SimpleGraph V} {v : V} (i : Bool) (h : ∀ y, F.Adj v y ↔ K.Adj v y) :
    hd G f F v i = hd G f K v i :=
  congrArg Set.ncard (Set.ext fun y => and_congr_left fun _ => h y)

theorem hd_add (F : SimpleGraph V) (v : V) :
    hd G f F v false + hd G f F v true = d F v := by
  have e : F.neighborSet v = {y | F.Adj v y ∧ side G f v y = false} ∪
      {y | F.Adj v y ∧ side G f v y = true} := by
    ext y
    change F.Adj v y ↔ (F.Adj v y ∧ _) ∨ (F.Adj v y ∧ _)
    cases side G f v y <;> simp
  unfold d hd
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  refine Set.disjoint_left.2 fun y h1 h2 => ?_
  have := h1.2.symm.trans h2.2
  simp at this

theorem hd_par {A B : SimpleGraph V} (h : Par (J G f) A B) (v : V) (i : Bool) :
    hd G f A v i + hd G f B v i = hd G f (J G f) v i := by
  have e : {y | (J G f).Adj v y ∧ side G f v y = i} = {y | A.Adj v y ∧ side G f v y = i} ∪
      {y | B.Adj v y ∧ side G f v y = i} := by
    ext y
    have := h.2 v y
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  unfold hd
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 fun y h1 h2 => h.1 v y h1.1 h2.1

theorem side_not {u : V} (h : ¬ Two G f u) (v : V) : side G f u v = false := by
  simp [side, h]

theorem side_two {u : V} (h : Two G f u) (v : V) : side G f u v = false ↔ Big G f v := by
  simp [side, h]

theorem hd_not {v : V} (h : ¬ Two G f v) (F : SimpleGraph V) :
    hd G f F v false = d F v ∧ hd G f F v true = 0 := by
  have t : hd G f F v true = 0 := by
    unfold hd
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro y hy
    have := (side_not h y).symm.trans hy.2
    simp at this
  have := hd_add (G := G) (f := f) F v
  omega

theorem not_two_of_three {v : V} (h : d G v = 3) : ¬ Two G f v := fun t => by
  have := t.1
  omega

variable (c : Cfg G f)
include c

theorem Cfg.leaf_not {x s : V} (h : f x = some s) (y : V) : f y ≠ some x := fun k => by
  have h1 := (c.fam.1 x s h).1
  have h2 := (c.fam.1 y x k).2.1
  omega

theorem Cfg.dJ_leaf {x s : V} (h : f x = some s) : d (J G f) x = 2 := by
  have l := c.fam.1 x s h
  have e : (J G f).neighborSet x = G.neighborSet x \ {s} := by
    ext y
    change G.Adj x y ∧ f x ≠ some y ∧ f y ≠ some x ↔ G.Adj x y ∧ ¬ y = s
    have := c.leaf_not h y
    rw [h, ne_eq, Option.some_inj]
    tauto
  have := Set.ncard_sdiff_singleton_add_one (show s ∈ G.neighborSet x from l.2.2) (Set.toFinite _)
  have l1 := l.1
  unfold d at l1 ⊢
  rw [e]
  omega

theorem Cfg.dJ_big {x : V} (h : Big G f x) : d (J G f) x = 3 := by
  rw [← h.1]
  refine d_congr fun y => ⟨fun k => k.1, fun k => ⟨k, ?_, fun e => ?_⟩⟩
  · rw [h.2]; simp
  · have := (c.fam.1 y x e).2.1
    have := h.1
    omega

theorem Cfg.centre_none {s : V} (h : d G s = 4) : f s = none := by
  cases k : f s with
  | none => rfl
  | some t =>
    have := (c.fam.1 s t k).1
    omega

theorem Cfg.dJ_cen {x s : V} (h : f x = some s) : d (J G f) s = 1 := by
  have l := c.fam.1 x s h
  have e : (J G f).neighborSet s = G.neighborSet s \ {y | f y = some s} := by
    ext y
    change G.Adj s y ∧ f s ≠ some y ∧ f y ≠ some s ↔ G.Adj s y ∧ ¬ f y = some s
    rw [c.centre_none l.2.1]
    simp
  have sub : {y | f y = some s} ⊆ G.neighborSet s := fun y hy => (c.fam.1 y s hy).2.2.symm
  have := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
  have h3 := c.fam.2 x s h
  have l1 := l.2.1
  unfold d at l1 ⊢
  rw [e]
  omega

theorem Cfg.J_free {s : V} (h : d G s = 4) (hf : ∀ x, f x ≠ some s) (y : V) :
    (J G f).Adj s y ↔ G.Adj s y := by
  change G.Adj s y ∧ _ ∧ _ ↔ _
  rw [c.centre_none h]
  have := hf y
  simp [this]

theorem Cfg.dJ_free {s : V} (h : d G s = 4) (hf : ∀ x, f x ≠ some s) : d (J G f) s = 4 := by
  rw [← h]
  exact d_congr (c.J_free h hf)

theorem Cfg.hd_two {s : V} (h : Two G f s) :
    hd G f (J G f) s false = 2 ∧ hd G f (J G f) s true = 2 := by
  have a : hd G f (J G f) s false = 2 := by
    rw [← h.2.2]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    simp only [Set.mem_setOf_eq]
    rw [side_two h, c.J_free h.1 h.2.1]
  have b := hd_add (G := G) (f := f) (J G f) s
  rw [c.dJ_free h.1 h.2.1] at b
  omega

theorem Cfg.cases (v : V) : (∃ s, f v = some s) ∨ Big G f v ∨ (∃ x, f x = some v) ∨
    (d G v = 4 ∧ ∀ x, f x ≠ some v) := by
  by_cases h1 : ∃ s, f v = some s
  · exact Or.inl h1
  by_cases h2 : ∃ x, f x = some v
  · exact Or.inr (Or.inr (Or.inl h2))
  have n : f v = none := by
    cases k : f v with
    | none => rfl
    | some t => exact absurd ⟨t, k⟩ h1
  rcases c.deg v with h | h
  · exact Or.inr (Or.inl ⟨h, n⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h, fun x hx => h2 ⟨x, hx⟩⟩))

omit c
end Star

/- Admissible colourings -/

section Colour
variable (G : SimpleGraph V) (f : V → Option V)

def Exc (A B : SimpleGraph V) (p : V × Bool) : Prop :=
  Even (hd G f (J G f) p.1 p.2) ∧ hd G f A p.1 p.2 ≠ hd G f B p.1 p.2

structure Col (A B : SimpleGraph V) : Prop where
  par : Par (J G f) A B
  odd : ∀ v i, Odd (hd G f (J G f) v i) →
    hd G f A v i ≤ hd G f B v i + 1 ∧ hd G f B v i ≤ hd G f A v i + 1
  lf : ∀ p, Exc G f A B p → (∃ s, f p.1 = some s) ∧ ∃ y t, f y = some t ∧ (J G f).Adj p.1 y
  uniq : ∀ p q, (Node G f).Reachable p q → Exc G f A B p → Exc G f A B q → p = q
  far : ∀ p q, (Node G f).Reachable p q → Exc G f A B p → Even (hd G f (J G f) q.1 q.2)

variable {G f}

theorem Exc.symm {A B : SimpleGraph V} {p : V × Bool} (h : Exc G f A B p) : Exc G f B A p :=
  ⟨h.1, h.2.symm⟩

theorem Col.symm {A B : SimpleGraph V} (h : Col G f A B) : Col G f B A :=
  ⟨h.par.symm, fun v i o => (h.odd v i o).symm, fun p e => h.lf p e.symm,
    fun p q r e k => h.uniq p q r e.symm k.symm, fun p q r e => h.far p q r e.symm⟩

variable (c : Cfg G f)
include c

theorem Col.free {A B : SimpleGraph V} (h : Col G f A B) {s : V} (hs : d G s = 4) (i : Bool) :
    ¬ Exc G f A B (s, i) := fun e => by
  obtain ⟨t, ht⟩ := (h.lf _ e).1
  have := c.centre_none hs
  rw [this] at ht
  simp at ht

theorem Col.le_two {A B : SimpleGraph V} (h : Col G f A B) (v : V) : d A v ≤ 2 := by
  have a := h.par.d_add v
  rcases c.cases v with ⟨s, hs⟩ | hb | ⟨x, hx⟩ | ⟨h4, hf⟩
  · have := c.dJ_leaf hs
    omega
  · have j := c.dJ_big hb
    have n := not_two_of_three (f := f) hb.1
    have o := h.odd v false (by rw [(hd_not n _).1, j]; decide)
    rw [(hd_not n _).1, (hd_not n _).1] at o
    omega
  · have := c.dJ_cen hx
    omega
  · have ev : ∀ i, Even (hd G f (J G f) v i) → hd G f A v i = hd G f B v i := fun i e => by
      by_contra k
      exact h.free c h4 i ⟨e, k⟩
    have sA := hd_add (G := G) (f := f) A v
    by_cases t : Two G f v
    · have k := c.hd_two t
      have p1 := hd_par h.par v false
      have p2 := hd_par h.par v true
      have e1 := ev false (by rw [k.1]; decide)
      have e2 := ev true (by rw [k.2]; decide)
      omega
    · have j := c.dJ_free h4 hf
      have e1 := ev false (by rw [(hd_not t _).1, j]; decide)
      rw [(hd_not t _).1, (hd_not t _).1] at e1
      omega

/-- Assume `Cfg G f` and `Col G f A B`.  A set in which every vertex has two `A`-neighbours inside
the set consists of `Big` vertices. -/
theorem Col.block {A B : SimpleGraph V} (h : Col G f A B) (U : Set V)
    (hU : ∀ v ∈ U, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A.Adj v x ∧ A.Adj v y) : ∀ v ∈ U, Big G f v := by
  have leafExc : ∀ v ∈ U, ∀ s, f v = some s → Exc G f A B (v, false) := by
    intro v hv s hs
    obtain ⟨x, _, y, _, xy, vx, vy⟩ := hU v hv
    have t := two_le_d xy vx vy
    have j := c.dJ_leaf hs
    have a := h.par.d_add v
    have n := not_two_of_three (f := f) (c.fam.1 v s hs).1
    refine ⟨?_, ?_⟩
    · change Even (hd G f (J G f) v false)
      rw [(hd_not n _).1, j]; decide
    · change hd G f A v false ≠ hd G f B v false
      rw [(hd_not n _).1, (hd_not n _).1]
      omega
  have noLeaf : ∀ v ∈ U, ∀ s, f v ≠ some s := by
    intro v hv s hs
    have e := leafExc v hv s hs
    obtain ⟨-, z, t, hz, vz⟩ := h.lf _ e
    change (J G f).Adj v z at vz
    have zU : z ∈ U := by
      obtain ⟨x, hx, y, hy, xy, vx, vy⟩ := hU v hv
      by_contra k
      exact xy (eq_of_d_le_two (c.dJ_leaf hs).le vz (h.par.left vx) (h.par.left vy)
        (fun e => k (e ▸ hx)) (fun e => k (e ▸ hy)))
    have e' := leafExc z zU t hz
    have n1 := not_two_of_three (f := f) (c.fam.1 v s hs).1
    have n2 := not_two_of_three (f := f) (c.fam.1 z t hz).1
    have a : (Node G f).Adj (v, false) (z, false) := ⟨vz, (side_not n1 _).symm, (side_not n2 _).symm⟩
    have := h.uniq _ _ a.reachable e e'
    exact vz.ne (congrArg Prod.fst this)
  intro v hv
  rcases c.cases v with ⟨s, hs⟩ | hb | ⟨x, hx⟩ | ⟨h4, hf⟩
  · exact absurd hs (noLeaf v hv s)
  · exact hb
  · exfalso
    obtain ⟨x', _, y, _, xy, vx, vy⟩ := hU v hv
    have := two_le_d xy vx vy
    have := h.par.d_add v
    have := c.dJ_cen hx
    omega
  · exfalso
    obtain ⟨x, hx, y, hy, xy, vx, vy⟩ := hU v hv
    have big : ∀ z ∈ U, A.Adj v z → Big G f z := by
      intro z hz vz
      have g : G.Adj v z := (h.par.left vz).1
      rcases c.deg z with k | k
      · refine ⟨k, ?_⟩
        cases e : f z with
        | none => rfl
        | some t => exact absurd e (noLeaf z hz t)
      · exfalso
        rcases c.ind v z g h4 k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact hf t ht
        · obtain ⟨p, _, q, _, pq, zp, zq⟩ := hU z hz
          have := two_le_d pq zp zq
          have := h.par.d_add z
          have := c.dJ_cen ht
          omega
    have bx := big x hx vx
    have by' := big y hy vy
    have two : 2 ≤ {x | G.Adj v x ∧ Big G f x}.ncard := by
      rw [← Set.ncard_pair xy]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z (rfl | rfl)
      · exact ⟨(h.par.left vx).1, bx⟩
      · exact ⟨(h.par.left vy).1, by'⟩
    have t : Two G f v := ⟨h4, hf, le_antisymm (c.mx v h4 hf) two⟩
    have k := c.hd_two t
    have p1 := hd_par h.par v false
    have e1 : hd G f A v false = hd G f B v false := by
      by_contra e
      exact h.free c h4 false ⟨by change Even (hd G f (J G f) v false); rw [k.1]; decide, e⟩
    have : 2 ≤ hd G f A v false := by
      rw [← Set.ncard_pair xy]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z (rfl | rfl)
      · exact ⟨vx, (side_two t _).2 bx⟩
      · exact ⟨vy, (side_two t _).2 by'⟩
    omega

theorem Col.cycle_big {A B : SimpleGraph V} (h : Col G f A B) {u : V} {w : A.Walk u u}
    (hw : w.IsCycle) : ∀ x ∈ w.support, Big G f x := by
  refine h.block c {x | x ∈ w.support} fun v hv => ?_
  obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hv
  exact ⟨y, w.snd_mem_support_of_mem_edges hy, z, w.snd_mem_support_of_mem_edges hz, yz,
    w.adj_of_mem_edges hy, w.adj_of_mem_edges hz⟩

/-- An edge of `A` between two `Big` vertices of `A`-degree at least two can move to `B`. -/
theorem Col.move {A B : SimpleGraph V} (h : Col G f A B) {v x : V} (bv : Big G f v)
    (bx : Big G f x) (vx : A.Adj v x) (dv : 2 ≤ d A v) (dx : 2 ≤ d A x) :
    Col G f (A \ edge v x) (B ⊔ edge v x) := by
  have ne := vx.ne
  have par : Par (J G f) (A \ edge v x) (B ⊔ edge v x) := by
    refine ⟨fun s t h1 h2 => ?_, fun s t => ?_⟩
    · rcases h2 with h2 | h2
      · exact h.par.1 s t h1.1 h2
      · exact h1.2 h2
    · have := h.par.2 s t
      have k : (edge v x).Adj s t → A.Adj s t := by
        rw [edge_iff ne]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact vx
        · exact vx.symm
      rw [sdiff_adj, sup_adj]
      tauto
  have oA : ∀ w i, w ≠ v → w ≠ x → hd G f (A \ edge v x) w i = hd G f A w i := by
    intro w i wv wx
    refine hd_congr i fun y => ?_
    rw [sdiff_adj, edge_iff ne]
    tauto
  have oB : ∀ w i, w ≠ v → w ≠ x → hd G f (B ⊔ edge v x) w i = hd G f B w i := by
    intro w i wv wx
    refine hd_congr i fun y => ?_
    rw [sup_adj, edge_iff ne]
    tauto
  have e1 := d_sdiff_left vx
  have e2 := d_sdiff_right vx
  have at' : ∀ w, Big G f w → 2 ≤ d A w → d (A \ edge v x) w + 1 = d A w →
      hd G f (A \ edge v x) w false = 1 ∧ hd G f (B ⊔ edge v x) w false = 2 ∧
      hd G f (A \ edge v x) w true = 0 ∧ hd G f (B ⊔ edge v x) w true = 0 := by
    intro w bw dw e
    have n := not_two_of_three (f := f) bw.1
    have := h.le_two c w
    have p := par.d_add w
    have := c.dJ_big bw
    rw [(hd_not n _).1, (hd_not n _).1, (hd_not n _).2, (hd_not n _).2]
    omega
  have av := at' v bv dv e1
  have ax := at' x bx dx e2
  have ex : ∀ p, Exc G f (A \ edge v x) (B ⊔ edge v x) p → Exc G f A B p := by
    rintro ⟨w, i⟩ ⟨h1, h2⟩
    change Even (hd G f (J G f) w i) at h1
    change hd G f (A \ edge v x) w i ≠ hd G f (B ⊔ edge v x) w i at h2
    have bad : ∀ w, Big G f w → (hd G f (A \ edge v x) w false = 1 ∧
        hd G f (B ⊔ edge v x) w false = 2 ∧ hd G f (A \ edge v x) w true = 0 ∧
        hd G f (B ⊔ edge v x) w true = 0) → Even (hd G f (J G f) w i) →
        hd G f (A \ edge v x) w i ≠ hd G f (B ⊔ edge v x) w i → False := by
      intro w bw aw h1 h2
      cases i with
      | false =>
        rw [(hd_not (not_two_of_three (f := f) bw.1) _).1, c.dJ_big bw] at h1
        exact absurd h1 (by decide)
      | true => exact h2 (aw.2.2.1.trans aw.2.2.2.symm)
    by_cases wv : w = v
    · subst wv
      exact (bad w bv av h1 h2).elim
    by_cases wx : w = x
    · subst wx
      exact (bad w bx ax h1 h2).elim
    rw [oA w i wv wx, oB w i wv wx] at h2
    exact ⟨h1, h2⟩
  refine ⟨par, ?_, fun p e => h.lf p (ex p e), fun p q r e k => h.uniq p q r (ex p e) (ex q k),
    fun p q r e => h.far p q r (ex p e)⟩
  intro w i o
  by_cases wv : w = v
  · subst wv
    cases i <;> omega
  by_cases wx : w = x
  · subst wx
    cases i <;> omega
  rw [oA w i wv wx, oB w i wv wx]
  exact h.odd w i o

/-- Assume `Cfg G f` and `Col G f A B`.  If no `A'`, `B'` with `Col G f A' B'` have a larger sum
`rho A' + rho B'`, then `A` has no cycle. -/
theorem Col.acyclic {A B : SimpleGraph V} (h : Col G f A B)
    (mx : ∀ A' B', Col G f A' B' → rho A' + rho B' ≤ rho A + rho B) : A.IsAcyclic := by
  intro u w hw
  have big := h.cycle_big c hw
  have deg : ∀ x ∈ w.support, 2 ≤ d A x := by
    intro x hx
    obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hx
    exact two_le_d yz (w.adj_of_mem_edges hy) (w.adj_of_mem_edges hz)
  have dB : ∀ x ∈ w.support, d B x ≤ 1 := by
    intro x hx
    have := deg x hx
    have := h.par.d_add x
    have := c.dJ_big (big x hx)
    omega
  have hu := w.start_mem_support
  obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hu
  have joined : ∀ y, s(u, y) ∈ w.edges → B.Reachable u y := by
    intro y hy
    have sy := w.snd_mem_support_of_mem_edges hy
    have a := w.adj_of_mem_edges hy
    by_contra k
    have m := mx _ _ (h.move c (big u hu) (big y sy) a (deg u hu) (deg y sy))
    have r1 := rho_del hw hy
    have r2 := rho_lt a.ne k
    omega
  have sy := w.snd_mem_support_of_mem_edges hy
  have sz := w.snd_mem_support_of_mem_edges hz
  exact yz (ends (h.symm.le_two c) (dB u hu) (dB y sy) (dB z sz) (w.adj_of_mem_edges hy).ne
    (w.adj_of_mem_edges hz).ne (joined y hy) (joined z hz))

theorem Col.exists_acyclic (ex : ∃ A B, Col G f A B) :
    ∃ A B, Col G f A B ∧ A.IsAcyclic ∧ B.IsAcyclic := by
  classical
  obtain ⟨A₀, B₀, h₀⟩ := ex
  obtain ⟨⟨A, B⟩, h, mx⟩ := Set.exists_max_image
    {q : SimpleGraph V × SimpleGraph V | Col G f q.1 q.2} (fun q => rho q.1 + rho q.2)
    (Set.toFinite _) ⟨(A₀, B₀), h₀⟩
  refine ⟨A, B, h, h.acyclic c fun A' B' h' => mx (A', B') h', h.symm.acyclic c fun A' B' h' => ?_⟩
  have := mx (B', A') h'.symm
  change rho B' + rho A' ≤ rho A + rho B at this
  change rho A' + rho B' ≤ rho B + rho A
  omega

omit c

def swap (Z : Set (V × Bool)) (A B : SimpleGraph V) (hA : A ≤ J G f) (hB : B ≤ J G f)
    (cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z) : SimpleGraph V where
  Adj u v := (A.Adj u v ∧ (u, side G f u v) ∉ Z) ∨ (B.Adj u v ∧ (u, side G f u v) ∈ Z)
  symm := ⟨fun u v h => by
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨h.symm, fun m => k (cl (v, side G f v u) (u, side G f u v)
        ⟨hA h.symm, rfl, rfl⟩ m)⟩
    · exact Or.inr ⟨h.symm, cl (u, side G f u v) (v, side G f v u) ⟨hB h, rfl, rfl⟩ k⟩⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact A.loopless.irrefl v h
    · exact B.loopless.irrefl v h⟩

open Classical in
theorem hd_swap {Z : Set (V × Bool)} {A B : SimpleGraph V} {hA : A ≤ J G f} {hB : B ≤ J G f}
    {cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z} (v : V) (i : Bool) :
    hd G f (swap Z A B hA hB cl) v i = if (v, i) ∈ Z then hd G f B v i else hd G f A v i := by
  by_cases h : (v, i) ∈ Z
  · rw [if_pos h]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h1 | h1, rfl⟩
      · exact absurd h h1.2
      · exact ⟨h1.1, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨Or.inr ⟨h1, h⟩, rfl⟩
  · rw [if_neg h]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h1 | h1, rfl⟩
      · exact ⟨h1.1, rfl⟩
      · exact absurd h1.2 h
    · rintro ⟨h1, rfl⟩
      exact ⟨Or.inl ⟨h1, h⟩, rfl⟩

theorem Col.swap {Z : Set (V × Bool)} {A B : SimpleGraph V} (h : Col G f A B)
    (cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z) :
    Col G f (Ten.swap Z A B h.par.left h.par.right cl)
      (Ten.swap Z B A h.par.right h.par.left cl) := by
  have ex : ∀ p, Exc G f (Ten.swap Z A B h.par.left h.par.right cl)
      (Ten.swap Z B A h.par.right h.par.left cl) p → Exc G f A B p := by
    rintro ⟨v, i⟩ ⟨h1, h2⟩
    refine ⟨h1, fun k => h2 ?_⟩
    change hd G f A v i = hd G f B v i at k
    change hd G f _ v i = hd G f _ v i
    rw [hd_swap, hd_swap, k]
  refine ⟨⟨?_, ?_⟩, ?_, fun p e => h.lf p (ex p e), fun p q r e k => h.uniq p q r (ex p e) (ex q k),
    fun p q r e => h.far p q r (ex p e)⟩
  · rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact h.par.1 x y h1 k1
    · exact h2 k2
    · exact k2 h2
    · exact h.par.1 x y k1 h1
  · intro x y
    have := h.par.2 x y
    change _ ↔ ((_ ∧ _) ∨ (_ ∧ _)) ∨ ((_ ∧ _) ∨ (_ ∧ _))
    tauto
  · intro v i o
    have := h.odd v i o
    rw [hd_swap, hd_swap]
    split_ifs <;> omega

include c in
theorem Col.swap_acyclic {Z : Set (V × Bool)} {A B : SimpleGraph V} (h : Col G f A B)
    (cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z)
    (ev : ∀ p ∈ Z, Even (hd G f (J G f) p.1 p.2)) (hA : A.IsAcyclic) :
    (Ten.swap Z A B h.par.left h.par.right cl).IsAcyclic := by
  intro u w hw
  have big := (h.swap cl).cycle_big c hw
  have t : ∀ e ∈ w.edges, e ∈ A.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have bx := big x (w.fst_mem_support_of_mem_edges he)
      have n := not_two_of_three (f := f) bx.1
      rcases w.adj_of_mem_edges he with k | k
      · exact k.1
      · have := ev _ k.2
        change Even (hd G f (J G f) x (side G f x y)) at this
        rw [side_not n, (hd_not n _).1, c.dJ_big bx] at this
        exact absurd this (by decide)
  exact hA (w.transfer A t) (hw.transfer t)

end Colour

/- Existence of an admissible colouring -/

section Exist
variable (G : SimpleGraph V) (f : V → Option V)

def Ext : SimpleGraph (Option (V × Bool)) where
  Adj a b := match a, b with
    | none, none => False
    | none, some p => Odd (hd G f (J G f) p.1 p.2)
    | some p, none => Odd (hd G f (J G f) p.1 p.2)
    | some p, some q => (Node G f).Adj p q
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact Adj.symm (G := Node G f) h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact (Node G f).loopless.irrefl _ h⟩

def down (F : SimpleGraph (Option (V × Bool))) : SimpleGraph V where
  Adj u v := u ≠ v ∧ F.Adj (some (u, side G f u v)) (some (v, side G f v u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G f}

open Classical in
theorem d_ext {F : SimpleGraph (Option (V × Bool))} (hF : F ≤ Ext G f) (p : V × Bool) :
    d F (some p) = hd G f (down G f F) p.1 p.2 + if F.Adj (some p) none then 1 else 0 := by
  let g : V → Option (V × Bool) := fun y => some (y, side G f y p.1)
  have ig : Function.Injective g := fun x y h => by
    have := Option.some_inj.1 h
    exact congrArg Prod.fst this
  have e1 : g '' {y | (down G f F).Adj p.1 y ∧ side G f p.1 y = p.2} =
      {q | F.Adj (some p) q ∧ q ≠ none} := by
    ext q
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, by simp [g]⟩
      have := h1.2
      rw [h2] at this
      exact this
    · rintro ⟨h1, h2⟩
      cases q with
      | none => exact absurd rfl h2
      | some q =>
        obtain ⟨a1, a2, a3⟩ : (Node G f).Adj p q := hF h1
        have k : g q.1 = some q := by
          change some (q.1, side G f q.1 p.1) = some q
          rw [← a3]
        refine ⟨q.1, ⟨⟨a1.ne, ?_⟩, a2.symm⟩, k⟩
        rw [← a2, ← a3]
        exact h1
  have e2 : F.neighborSet (some p) = {q | F.Adj (some p) q ∧ q ≠ none} ∪
      {q | F.Adj (some p) none ∧ q = none} := by
    ext q
    change F.Adj (some p) q ↔ (F.Adj (some p) q ∧ q ≠ none) ∨ (F.Adj (some p) none ∧ q = none)
    by_cases h : q = none
    · subst h; simp
    · simp [h]
  have dis : Disjoint {q | F.Adj (some p) q ∧ q ≠ none} {q | F.Adj (some p) none ∧ q = none} :=
    Set.disjoint_left.2 fun q h1 h2 => h1.2 h2.2
  unfold d hd
  rw [e2, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), ← e1,
    Set.ncard_image_of_injective _ ig]
  congr 1
  by_cases h : F.Adj (some p) none
  · simp [h]
  · simp [h]

theorem down_ext : ∀ u v, (down G f (Ext G f)).Adj u v ↔ (J G f).Adj u v := fun u v =>
  ⟨fun h => h.2.1, fun h => ⟨h.ne, h, rfl, rfl⟩⟩

theorem even_some (p : V × Bool) : Even (d (Ext G f) (some p)) := by
  classical
  rw [d_ext le_rfl, hd_congr p.2 (down_ext p.1)]
  by_cases h : Odd (hd G f (J G f) p.1 p.2)
  · rw [if_pos (show (Ext G f).Adj (some p) none from h)]
    exact h.add_odd odd_one
  · rw [if_neg (show ¬ (Ext G f).Adj (some p) none from h), add_zero]
    exact Nat.not_odd_iff_even.1 h

theorem d_node (p : V × Bool) : d (Node G f) p = hd G f (J G f) p.1 p.2 := by
  have ig : Function.Injective fun y : V => (y, side G f y p.1) :=
    fun x y h => congrArg Prod.fst h
  unfold d hd
  rw [← Set.ncard_image_of_injective _ ig]
  refine congrArg Set.ncard (Set.ext fun q => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q.1, ⟨h1, h2.symm⟩, Prod.ext rfl h3.symm⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2.symm, rfl⟩

theorem even_none : Even (d (Ext G f) none) := by
  classical
  have h := (Node G f).even_card_odd_degree_vertices
  have e : (Ext G f).neighborSet none =
      some '' ((Finset.univ.filter fun p => Odd ((Node G f).degree p) : Finset (V × Bool)) :
        Set (V × Bool)) := by
    ext q
    cases q with
    | none =>
      constructor
      · intro h; exact h.elim
      · rintro ⟨p, _, h⟩; simp at h
    | some p =>
      have k : (Node G f).degree p = hd G f (J G f) p.1 p.2 := by
        rw [← d_node]
        unfold d
        rw [Set.ncard_eq_toFinset_card', ← (Node G f).neighborFinset_def,
          (Node G f).card_neighborFinset_eq_degree]
      constructor
      · intro h
        refine ⟨p, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, k]
        exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨q, hq, h⟩
        obtain rfl := Option.some_inj.1 h
        rw [Finset.mem_coe, Finset.mem_filter, k] at hq
        exact hq.2
  unfold d
  rw [e, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
  exact h

theorem Cfg.exists_col (c : Cfg G f) : ∃ A B, Col G f A B := by
  classical
  let T : Set (Option (V × Bool)) := {o | o = none ∨ (¬ (Ext G f).Reachable o none ∧
    ∃ p, o = some p ∧ (∃ s, f p.1 = some s) ∧ ∃ y t, f y = some t ∧ (J G f).Adj p.1 y)}
  have hT : ∀ (u : Option (V × Bool)) (p : (Ext G f).Walk u u), Odd p.length →
      ∃ w ∈ T, (Ext G f).Reachable u w := by
    intro u w ho
    by_contra no
    have nn : ¬ (Ext G f).Reachable u none := fun r => no ⟨none, Or.inl rfl, r⟩
    let cl : Option (V × Bool) → Prop := fun o => ∃ p s, o = some p ∧ f p.1 = some s
    have key := (walk_parity cl w ?_).2 Iff.rfl
    · exact (Nat.not_even_iff_odd.2 ho) key
    intro x y rx xy
    have ry : (Ext G f).Reachable u y := rx.trans xy.reachable
    cases x with
    | none => exact absurd rx nn
    | some p =>
    cases y with
    | none => exact absurd ry nn
    | some q =>
    have pq : (Node G f).Adj p q := xy
    have ev : ∀ p, (Ext G f).Reachable u (some p) → ¬ Odd (hd G f (J G f) p.1 p.2) := by
      intro p r o
      have a : (Ext G f).Adj (some p) none := o
      exact nn (r.trans a.reachable)
    have four : ∀ p q, (Ext G f).Reachable u (some p) → (Node G f).Adj p q → ¬ cl (some p) →
        d G p.1 = 4 := by
      intro p q r a nc
      rcases c.deg p.1 with h3 | h4
      · exfalso
        have n := not_two_of_three (f := f) h3
        have b : Big G f p.1 := by
          refine ⟨h3, ?_⟩
          cases e : f p.1 with
          | none => rfl
          | some s => exact absurd ⟨p, s, rfl, e⟩ nc
        have o := ev p r
        rw [a.2.1, side_not n, (hd_not n _).1, c.dJ_big b] at o
        exact o (by decide)
      · exact h4
    constructor
    · rintro ⟨p', s, e, hs⟩ ⟨q', t, e', ht⟩
      obtain rfl := Option.some_inj.1 e
      obtain rfl := Option.some_inj.1 e'
      exact no ⟨some p, Or.inr ⟨fun r => nn (rx.trans r), p, rfl, ⟨s, hs⟩, q.1, t, ht, pq.1⟩, rx⟩
    · intro nq
      by_contra np
      have cen : ∀ p q, (Ext G f).Reachable u (some p) → (Node G f).Adj p q →
          ¬ ∃ x, f x = some p.1 := by
        rintro p q r a ⟨x, hx⟩
        have n : ¬ Two G f p.1 := fun t => t.2.1 x hx
        have o := ev p r
        rw [a.2.1, side_not n, (hd_not n _).1, c.dJ_cen hx] at o
        exact o (by decide)
      rcases c.ind p.1 q.1 pq.1.1 (four p q rx pq np) (four q p ry pq.symm nq) with k | k
      · exact cen p q rx pq k
      · exact cen q p ry pq.symm k
  have evE : ∀ x, Even (d (Ext G f) x) := fun x => by
    cases x with
    | none => exact even_none
    | some p => exact even_some p
  obtain ⟨P, Q, par, inT, un⟩ := splitT _ (Ext G f) rfl evE T hT
  have hP := par.left
  have hQ := par.right
  have parJ : Par (J G f) (down G f P) (down G f Q) := by
    refine ⟨fun x y h1 h2 => par.1 _ _ h1.2 h2.2, fun x y => ?_⟩
    rw [← down_ext]
    have := par.2 (some (x, side G f x y)) (some (y, side G f y x))
    change (x ≠ y ∧ _) ↔ (x ≠ y ∧ _) ∨ (x ≠ y ∧ _)
    tauto
  have dP := d_ext hP
  have dQ := d_ext hQ
  have ex : ∀ p, Exc G f (down G f P) (down G f Q) p → d P (some p) ≠ d Q (some p) := by
    intro p h
    have o : ¬ (Ext G f).Adj (some p) none := fun k => (Nat.not_odd_iff_even.2 h.1) k
    rw [dP, dQ, if_neg fun k => o (hP k), if_neg fun k => o (hQ k)]
    exact h.2
  have lift : ∀ {p q}, (Node G f).Reachable p q → (Ext G f).Reachable (some p) (some q) := by
    rintro p q ⟨w⟩
    exact ⟨w.map (⟨some, fun h => h⟩ : Node G f →g Ext G f)⟩
  have exT : ∀ p, Exc G f (down G f P) (down G f Q) p → ¬ (Ext G f).Reachable (some p) none ∧
      (∃ s, f p.1 = some s) ∧ ∃ y t, f y = some t ∧ (J G f).Adj p.1 y := by
    intro p h
    rcases inT _ (ex p h) with k | ⟨k1, q, k2, k3⟩
    · simp at k
    · obtain rfl := Option.some_inj.1 k2
      exact ⟨k1, k3⟩
  refine ⟨down G f P, down G f Q, parJ, ?_, fun p h => (exT p h).2, ?_, ?_⟩
  · intro v i o
    have a : (Ext G f).Adj (some (v, i)) none := o
    have b : d P (some (v, i)) = d Q (some (v, i)) := by
      by_contra k
      rcases inT _ k with k | ⟨k1, _⟩
      · simp at k
      · exact k1 a.reachable
    rw [dP, dQ] at b
    change hd G f _ v i + _ = hd G f _ v i + _ at b
    split_ifs at b <;> omega
  · intro p q r h1 h2
    exact Option.some_inj.1 (un _ _ (lift r) (ex p h1) (ex q h2))
  · intro p q r h
    by_contra o
    rw [Nat.not_even_iff_odd] at o
    have a : (Ext G f).Adj (some q) none := o
    exact (exT p h).1 ((lift r).trans a.reachable)

end Exist

/- Choosing the stars, and putting them back -/

theorem exists_cfg (G : SimpleGraph V) (deg : ∀ v, d G v = 3 ∨ d G v = 4)
    (f₀ : V → Option V) (hf₀ : Fam G f₀)
    (ind : ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 →
      (∃ x, f₀ x = some u) ∨ ∃ x, f₀ x = some v) : ∃ f, Cfg G f := by
  classical
  obtain ⟨f, hf, mx⟩ := Set.exists_max_image {f : V → Option V | Fam G f ∧ ∀ x s, f₀ x = some s → f x = some s}
    (fun f => {x | f x ≠ none}.ncard) (Set.toFinite _)
    ⟨f₀, hf₀, fun _ _ h => h⟩
  obtain ⟨hf, ext⟩ := hf
  refine ⟨f, deg, fun u v a hu hv => (ind u v a hu hv).imp (fun ⟨x, hx⟩ => ⟨x, ext x u hx⟩)
    fun ⟨x, hx⟩ => ⟨x, ext x v hx⟩, hf, fun s hs free => ?_⟩
  by_contra big
  obtain ⟨t, ht, t3⟩ := Set.exists_subset_card_eq
    (show 3 ≤ {x | G.Adj s x ∧ Big G f x}.ncard by omega)
  let g : V → Option V := fun x => if x ∈ t then some s else f x
  have gt : ∀ x ∈ t, g x = some s := fun x hx => if_pos hx
  have gn : ∀ x ∉ t, g x = f x := fun x hx => if_neg hx
  have gs : ∀ x, g x = some s → x ∈ t := fun x hx => by
    by_contra k
    rw [gn x k] at hx
    exact free x hx
  have go : ∀ r, r ≠ s → ∀ x, g x = some r ↔ f x = some r := by
    intro r hr x
    by_cases k : x ∈ t
    · rw [gt x k, (ht k).2.2]
      simp [hr.symm]
    · rw [gn x k]
  have hg : Fam G g := by
    constructor
    · intro x r h
      by_cases k : r = s
      · subst k
        have m := ht (gs x h)
        exact ⟨m.2.1, hs, m.1.symm⟩
      · exact hf.1 x r ((go r k x).1 h)
    · intro x r h
      by_cases k : r = s
      · subst k
        rw [← t3]
        exact congrArg Set.ncard (Set.ext fun y => ⟨gs y, gt y⟩)
      · have := hf.2 x r ((go r k x).1 h)
        rw [← this]
        exact congrArg Set.ncard (Set.ext fun y => go r k y)
  have lt : {x | f x ≠ none}.ncard < {x | g x ≠ none}.ncard := by
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun k => ?_⟩ (Set.toFinite _)
    · by_cases m : x ∈ t
      · change g x ≠ none
        rw [gt x m]; simp
      · change g x ≠ none
        rw [gn x m]; exact hx
    · obtain ⟨x, hx⟩ : t.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        omega
      have : f x ≠ none := k (show g x ≠ none by rw [gt x hx]; simp)
      exact this (ht hx).2.2
  refine absurd (mx g ⟨hg, fun x r h => ?_⟩) (not_le.2 lt)
  have k := ext x r h
  exact (go r (fun e => free x (e ▸ k)) x).2 k

def Side (A B : SimpleGraph V) (a b c : V) : Prop :=
  (d A a = 1 ∧ d B a = 1 ∧ d A b = 1 ∧ d B b = 1 ∧ d A c = 1 ∧ d B c = 1) ∨
  (d B a = 0 ∧ d A b = 1 ∧ d B b = 1 ∧ d A c = 1 ∧ d B c = 1) ∨
  (d B a = 0 ∧ d A b = 0 ∧ d B c ≤ 1)

def Ready (f : V → Option V) (A B : SimpleGraph V) (s : V) : Prop :=
  ∃ a b c, (∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((d A s = 1 ∧ d B s = 0 ∧ Side A B a b c) ∨ (d B s = 1 ∧ d A s = 0 ∧ Side B A a b c))

theorem Dec.add {K A B : SimpleGraph V} {a b : V} (h : Dec K A B) (ab : a ≠ b)
    (n : ¬ K.Adj a b) (hA : IsLinearForest (A ⊔ edge a b)) :
    Dec (K ⊔ edge a b) (A ⊔ edge a b) B := by
  have o : ∀ x y, (edge a b).Adj x y → ¬ K.Adj x y := by
    intro x y
    rw [edge_iff ab]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact n
    · exact fun k => n k.symm
  refine ⟨hA, h.2.1, fun x y h1 h2 => ?_, fun x y => ?_⟩
  · rcases h1 with h1 | h1
    · exact h.2.2.1 x y h1 h2
    · exact o x y h1 ((h.2.2.2 x y).2 (Or.inr h2))
  · have := h.2.2.2 x y
    rw [sup_adj, sup_adj]
    tauto

omit [Fintype V] in
theorem reach_closed {F : SimpleGraph V} (S : V → Prop) (cl : ∀ x y, F.Adj x y → S x → S y)
    {x y : V} (r : F.Reachable x y) (hx : S x) : S y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (cl _ _ h hx)

theorem serve {K A B : SimpleGraph V} {s y z₁ z₂ : V} (h : Dec K A B) (sy : s ≠ y)
    (s1 : s ≠ z₁) (s2 : s ≠ z₂) (y1 : y ≠ z₁) (y2 : y ≠ z₂) (z12 : z₁ ≠ z₂)
    (ny : ¬ K.Adj s y) (n1 : ¬ K.Adj s z₁) (n2 : ¬ K.Adj s z₂)
    (As : d A s = 1) (Bs : d B s = 0) (Ay : d A y ≤ 1) (B1 : d B z₁ ≤ 1) (B2 : d B z₂ ≤ 1)
    (ry : ¬ A.Reachable s y) (rz : ¬ B.Reachable z₁ z₂) :
    ∃ A' B', Dec (K ⊔ edge s y ⊔ edge s z₁ ⊔ edge s z₂) A' B' ∧
      ∀ v, v ≠ s → v ≠ y → v ≠ z₁ → v ≠ z₂ → d A' v = d A v ∧ d B' v = d B v := by
  have e1 := h.add sy ny (lf_sup sy h.1 (by omega) Ay ry)
  have m1 : ¬ (K ⊔ edge s y).Adj s z₁ := by
    rintro (k | k)
    · exact n1 k
    · rcases (edge_iff sy).1 k with k | k
      · exact y1 k.2.symm
      · exact sy k.1
  have l1 : IsLinearForest (B ⊔ edge s z₁) := lf_sup s1 h.2.1 (by omega) B1 fun r => by
    have := reach_pos s1 r
    omega
  have e2 := (e1.symm.add s1 m1 l1)
  have m2 : ¬ (K ⊔ edge s y ⊔ edge s z₁).Adj s z₂ := by
    rintro ((k | k) | k)
    · exact n2 k
    · rcases (edge_iff sy).1 k with k | k
      · exact y2 k.2.symm
      · exact sy k.1
    · rcases (edge_iff s1).1 k with k | k
      · exact z12 k.2.symm
      · exact s1 k.1
  have noB : ∀ x, ¬ B.Adj s x := fun x k => by
    have := d_pos k
    omega
  have l2 : IsLinearForest (B ⊔ edge s z₁ ⊔ edge s z₂) := by
    refine lf_sup s2 l1 ?_ ?_ fun r => ?_
    · have := d_sup_le B s1 s
      omega
    · rw [d_sup_of_ne B s1 s2.symm z12.symm]
      exact B2
    · have := reach_closed (fun v => v = s ∨ B.Reachable z₁ v) ?_ r (Or.inl rfl)
      · rcases this with k | k
        · exact s2 k.symm
        · exact rz k
      · rintro x v (k | k) hx
        · rcases hx with rfl | hx
          · exact absurd k (noB v)
          · exact Or.inr (hx.trans k.reachable)
        · rcases (edge_iff s1).1 k with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr (Reachable.refl _)
          · exact Or.inl rfl
  have e3 := (e2.add s2 m2 l2).symm
  refine ⟨_, _, e3, fun v vs vy v1 v2 => ⟨?_, ?_⟩⟩
  · exact d_sup_of_ne A sy vs vy
  · rw [d_sup_of_ne _ s2 vs v2, d_sup_of_ne _ s1 vs v1]

/-- Put back a star whose leaves satisfy `Side`. -/
theorem serve_star {K A B : SimpleGraph V} {s a b c : V} (h : Dec K A B) (sa : s ≠ a)
    (sb : s ≠ b) (sc : s ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (na : ¬ K.Adj s a) (nb : ¬ K.Adj s b) (nc : ¬ K.Adj s c)
    (As : d A s = 1) (Bs : d B s = 0) (sd : Side A B a b c) :
    ∃ A' B', Dec (K ⊔ edge s a ⊔ edge s b ⊔ edge s c) A' B' ∧
      ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ c → d A' v = d A v ∧ d B' v = d B v := by
  have perm : ∀ y z₁ z₂, K ⊔ edge s y ⊔ edge s z₁ ⊔ edge s z₂ = K ⊔ edge s a ⊔ edge s b ⊔ edge s c →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ y ∧ v ≠ z₁ ∧ v ≠ z₂) →
      s ≠ y → s ≠ z₁ → s ≠ z₂ → y ≠ z₁ → y ≠ z₂ → z₁ ≠ z₂ →
      ¬ K.Adj s y → ¬ K.Adj s z₁ → ¬ K.Adj s z₂ →
      d A y ≤ 1 → d B z₁ ≤ 1 → d B z₂ ≤ 1 → ¬ A.Reachable s y → ¬ B.Reachable z₁ z₂ →
      ∃ A' B', Dec (K ⊔ edge s a ⊔ edge s b ⊔ edge s c) A' B' ∧
        ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ c → d A' v = d A v ∧ d B' v = d B v := by
    intro y z₁ z₂ e ne sy s1 s2 y1 y2 z12 ny n1 n2 Ay B1 B2 ry rz
    obtain ⟨A', B', h1, h2⟩ := serve h sy s1 s2 y1 y2 z12 ny n1 n2 As Bs Ay B1 B2 ry rz
    refine ⟨A', B', e ▸ h1, fun v vs va vb vc => ?_⟩
    obtain ⟨k1, k2, k3⟩ := ne v va vb vc
    exact h2 v vs k1 k2 k3
  have pa := perm a b c rfl (fun v h1 h2 h3 => ⟨h1, h2, h3⟩) sa sb sc ab ac bc na nb nc
  have pb := perm b a c (by ac_rfl) (fun v h1 h2 h3 => ⟨h2, h1, h3⟩) sb sa sc ab.symm bc ac nb na nc
  have pc := perm c a b (by ac_rfl) (fun v h1 h2 h3 => ⟨h3, h1, h2⟩) sc sa sb ac.symm bc.symm ab
    nc na nb
  have rA : ∀ x y, s ≠ x → s ≠ y → x ≠ y → d A x ≤ 1 → d A y ≤ 1 → A.Reachable s x →
      ¬ A.Reachable s y := fun x y sx sy xy hx hy r1 r2 =>
    xy (ends h.1.2 As.le hx hy sx sy r1 r2)
  have rB : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → d B x ≤ 1 → d B y ≤ 1 → d B z ≤ 1 →
      B.Reachable x y → ¬ B.Reachable x z := fun x y z xy xz yz hx hy hz r1 r2 =>
    yz (ends h.2.1.2 hx hy hz xy xz r1 r2)
  have iso : ∀ x y, x ≠ y → d B x = 0 → ¬ B.Reachable x y := fun x y xy hx r => by
    have := reach_pos xy r
    omega
  rcases sd with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h2, h3, h4, h5, h6⟩ | ⟨h2, h3, h6⟩
  · by_cases ra : A.Reachable s a
    · have rb := rA a b sa sb ab h1.le h3.le ra
      have rc := rA a c sa sc ac h1.le h5.le ra
      by_cases k : B.Reachable a c
      · exact pc h5.le h2.le h4.le rc
          (rB a c b ac ab bc.symm h2.le h6.le h4.le k)
      · exact pb h3.le h2.le h6.le rb k
    · by_cases k : B.Reachable b c
      · have k1 := rB b c a bc ab.symm ac.symm h4.le h6.le h2.le k
        have k2 := rB c b a bc.symm ac.symm ab.symm h6.le h4.le h2.le k.symm
        by_cases rb : A.Reachable s b
        · exact pc h5.le h2.le h4.le (rA b c sb sc bc h3.le h5.le rb) fun r => k1 r.symm
        · exact pb h3.le h2.le h6.le rb fun r => k2 r.symm
      · exact pa h1.le h4.le h6.le ra k
  · by_cases rb : A.Reachable s b
    · exact pc h5.le (by omega) h4.le (rA b c sb sc bc h3.le h5.le rb) (iso a b ab h2)
    · exact pb h3.le (by omega) h6.le rb (iso a c ac h2)
  · refine pb (by omega) (by omega) h6 (fun r => ?_) (iso a c ac h2)
    have := reach_pos sb.symm r.symm
    omega

theorem J_add {G : SimpleGraph V} {f g : V → Option V} {s a b c : V} (ga : G.Adj a s)
    (gb : G.Adj b s) (gc : G.Adj c s) (fib : ∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = c)
    (ns : f s = none) (gf : ∀ x r, g x = some r ↔ f x = some r ∧ r ≠ s) :
    J G f ⊔ edge s a ⊔ edge s b ⊔ edge s c = J G g := by
  ext u v
  rw [sup_adj, sup_adj, sup_adj, edge_iff ga.ne.symm, edge_iff gb.ne.symm,
    edge_iff gc.ne.symm]
  change ((( G.Adj u v ∧ f u ≠ some v ∧ f v ≠ some u) ∨ _) ∨ _) ∨ _ ↔
    G.Adj u v ∧ g u ≠ some v ∧ g v ≠ some u
  rw [ne_eq (g u), ne_eq (g v), gf, gf]
  have k1 := fib u
  have k2 := fib v
  constructor
  · rintro (((⟨h1, h2, h3⟩ | h) | h) | h)
    · exact ⟨h1, fun k => h2 k.1, fun k => h3 k.1⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ga.symm, fun k => by simp [ns] at k, fun k => k.2 rfl⟩
      · exact ⟨ga, fun k => k.2 rfl, fun k => by simp [ns] at k⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨gb.symm, fun k => by simp [ns] at k, fun k => k.2 rfl⟩
      · exact ⟨gb, fun k => k.2 rfl, fun k => by simp [ns] at k⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨gc.symm, fun k => by simp [ns] at k, fun k => k.2 rfl⟩
      · exact ⟨gc, fun k => k.2 rfl, fun k => by simp [ns] at k⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases p : f u = some v
    · have e : v = s := by
        by_contra e
        exact h2 ⟨p, e⟩
      subst e
      rcases k1.1 p with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    by_cases q : f v = some u
    · have e : u = s := by
        by_contra e
        exact h3 ⟨q, e⟩
      subst e
      rcases k2.1 q with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl (Or.inl (Or.inl ⟨h1, p, q⟩))

/-- Put back all stars, if each of them is `Ready`. -/
theorem serve_all (G : SimpleGraph V) (n : ℕ) : ∀ f : V → Option V, {x | f x ≠ none}.ncard = n →
    (∀ x s, f x = some s → d G x = 3 ∧ d G s = 4 ∧ G.Adj x s) →
    ∀ A B, Dec (J G f) A B → (∀ x s, f x = some s → Ready f A B s) → ∃ A' B', Dec G A' B' := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn fam A B D rd
  by_cases em : ∀ x, f x = none
  · refine ⟨A, B, ?_⟩
    have : J G f = G := by
      ext u v
      change G.Adj u v ∧ _ ∧ _ ↔ _
      simp [em]
    exact this ▸ D
  push_neg at em
  obtain ⟨x₀, hx₀⟩ := em
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hx₀
  obtain ⟨a, b, c, fib, ab, ac, bc, sd⟩ := rd x₀ s hs
  have fa := (fib a).2 (Or.inl rfl)
  have fb := (fib b).2 (Or.inr (Or.inl rfl))
  have fc := (fib c).2 (Or.inr (Or.inr rfl))
  have ns : f s = none := by
    cases k : f s with
    | none => rfl
    | some t =>
      have := (fam s t k).1
      have := (fam a s fa).2.1
      omega
  let g : V → Option V := fun x => if f x = some s then none else f x
  have g1 : ∀ x, f x = some s → g x = none := fun x h => if_pos h
  have g2 : ∀ x, f x ≠ some s → g x = f x := fun x h => if_neg h
  have gf : ∀ x r, g x = some r ↔ f x = some r ∧ r ≠ s := by
    intro x r
    by_cases h : f x = some s
    · rw [g1 x h, h]
      constructor
      · intro k; simp at k
      · rintro ⟨k1, k2⟩
        exact absurd (Option.some_inj.1 k1).symm k2
    · rw [g2 x h]
      refine ⟨fun k => ⟨k, fun e => h (e ▸ k)⟩, fun k => k.1⟩
  have ga := fam a s fa
  have gb := fam b s fb
  have gc := fam c s fc
  have eJ := J_add ga.2.2 gb.2.2 gc.2.2 fib ns gf
  have no : ∀ x, f x = some s → ¬ (J G f).Adj s x := fun x h k => k.2.2 h
  obtain ⟨A', B', D', same⟩ : ∃ A' B', Dec (J G g) A' B' ∧
      ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ c → d A' v = d A v ∧ d B' v = d B v := by
    rw [← eJ]
    rcases sd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact serve_star D ga.2.2.ne.symm gb.2.2.ne.symm gc.2.2.ne.symm ab ac bc (no a fa) (no b fb)
        (no c fc) h1 h2 h3
    · obtain ⟨B', A', k1, k2⟩ := serve_star D.symm ga.2.2.ne.symm gb.2.2.ne.symm gc.2.2.ne.symm
        ab ac bc (no a fa) (no b fb) (no c fc) h1 h2 h3
      exact ⟨A', B', k1.symm, fun v h1 h2 h3 h4 => (k2 v h1 h2 h3 h4).symm⟩
  have lt : {x | g x ≠ none}.ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun k => ?_⟩ (Set.toFinite _)
    · by_cases h : f x = some s
      · exact absurd (g1 x h) hx
      · change f x ≠ none
        rw [← g2 x h]; exact hx
    · exact k (show f a ≠ none by rw [fa]; simp) (g1 a fa)
  refine ih _ lt g rfl (fun x r h => fam x r ((gf x r).1 h).1) A' B' D' fun x r h => ?_
  obtain ⟨fr, rs⟩ := (gf x r).1 h
  obtain ⟨a', b', c', fib', n1, n2, n3, sd'⟩ := rd x r fr
  have keep : ∀ v, f v = some r → d A' v = d A v ∧ d B' v = d B v := by
    intro v hv
    have ne : ∀ w, f w = some s → v ≠ w := by
      rintro w hw rfl
      exact rs (Option.some_inj.1 (hv.symm.trans hw))
    refine same v ?_ (ne a fa) (ne b fb) (ne c fc)
    rintro rfl
    rw [ns] at hv
    simp at hv
  have keepr : d A' r = d A r ∧ d B' r = d B r := by
    have nr : ∀ w, f w = some s → r ≠ w := by
      rintro w hw rfl
      have := (fam r s hw).1
      have := (fam x r fr).2.1
      omega
    exact same r rs (nr a fa) (nr b fb) (nr c fc)
  refine ⟨a', b', c', fun y => ?_, n1, n2, n3, ?_⟩
  · rw [gf, ← fib' y]
    exact ⟨fun k => k.1, fun k => ⟨k, rs⟩⟩
  · have ka := keep a' ((fib' a').2 (Or.inl rfl))
    have kb := keep b' ((fib' b').2 (Or.inr (Or.inl rfl)))
    have kc := keep c' ((fib' c').2 (Or.inr (Or.inr rfl)))
    unfold Side at sd' ⊢
    rw [ka.1, ka.2, kb.1, kb.2, kc.1, kc.2, keepr.1, keepr.2]
    exact sd'

theorem demand (E : V → Prop) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ g : V → Prop, ∀ A B : SimpleGraph V,
      (∀ x, x = a ∨ x = b ∨ x = c → (E x → (g x → d B x = 0) ∧ (¬ g x → d A x = 0)) ∧
        (¬ E x → d A x = 1 ∧ d B x = 1) ∧ d A x + d B x = 2) →
      Side A B a b c ∨ Side A B b a c ∨ Side A B c a b ∨ Side A B a c b ∨ Side A B b c a := by
  classical
  by_cases ha : E a
  · by_cases hb : E b
    · refine ⟨fun x => x ≠ b, fun A B h => Or.inl (Or.inr (Or.inr ?_))⟩
      have h1 := (h a (Or.inl rfl)).1 ha
      have h2 := (h b (Or.inr (Or.inl rfl))).1 hb
      have h3 := h c (Or.inr (Or.inr rfl))
      refine ⟨h1.1 ab, h2.2 (fun k => k rfl), ?_⟩
      by_cases hc : E c
      · have := (h3.1 hc).1 bc.symm
        omega
      · have := h3.2.1 hc
        omega
    · by_cases hc : E c
      · refine ⟨fun x => x ≠ c, fun A B h => Or.inr (Or.inr (Or.inr (Or.inl
          (Or.inr (Or.inr ?_)))))⟩
        have h1 := (h a (Or.inl rfl)).1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).1 hc
        exact ⟨h1.1 ac, h3.2 (fun k => k rfl), by omega⟩
      · refine ⟨fun _ => True, fun A B h => Or.inl (Or.inr (Or.inl ?_))⟩
        have h1 := (h a (Or.inl rfl)).1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).2.1 hc
        exact ⟨h1.1 trivial, h2.1, h2.2, h3.1, h3.2⟩
  · by_cases hb : E b
    · by_cases hc : E c
      · refine ⟨fun x => x ≠ c, fun A B h => Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ?_)))))⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).1 hc
        exact ⟨h2.1 bc, h3.2 (fun k => k rfl), by omega⟩
      · refine ⟨fun _ => True, fun A B h => Or.inr (Or.inl (Or.inr (Or.inl ?_)))⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).2.1 hc
        exact ⟨h2.1 trivial, h1.1, h1.2, h3.1, h3.2⟩
    · by_cases hc : E c
      · refine ⟨fun _ => True, fun A B h => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ?_))))⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).1 hc
        exact ⟨h3.1 trivial, h1.1, h1.2, h2.1, h2.2⟩
      · refine ⟨fun _ => True, fun A B h => Or.inl (Or.inl ?_)⟩
        have h1 := (h a (Or.inl rfl)).2.1 ha
        have h2 := (h b (Or.inr (Or.inl rfl))).2.1 hb
        have h3 := (h c (Or.inr (Or.inr rfl))).2.1 hc
        exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

theorem independent_two (G : SimpleGraph V) (deg : ∀ v, d G v = 3 ∨ d G v = 4)
    (f₀ : V → Option V) (hf₀ : Fam G f₀)
    (ind : ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 →
      (∃ x, f₀ x = some u) ∨ ∃ x, f₀ x = some v) : ∃ A B, Dec G A B := by
  classical
  obtain ⟨f, c⟩ := exists_cfg G deg f₀ hf₀ ind
  obtain ⟨A, B, h, acA, acB⟩ := Col.exists_acyclic c c.exists_col
  let E : V → Prop := fun x => d A x ≠ d B x
  have wish : ∀ s, ∃ g : V → Prop, ∀ y, f y = some s → ∀ A' B' : SimpleGraph V,
      d A' s = d A s → d B' s = d B s →
      (∀ x, f x = some s → (E x → (g x → d A' x = 2 ∧ d B' x = 0) ∧
        (¬ g x → d A' x = 0 ∧ d B' x = 2)) ∧ (¬ E x → d A' x = 1 ∧ d B' x = 1)) →
      Ready f A' B' s := by
    intro s
    by_cases ex : ∃ x, f x = some s
    swap
    · exact ⟨fun _ => True, fun y k => absurd ⟨y, k⟩ ex⟩
    obtain ⟨x₀, hx₀⟩ := ex
    obtain ⟨a, b, e, ab, ae, be, he⟩ := Set.ncard_eq_three.1 (c.fam.2 x₀ s hx₀)
    have fib : ∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = e := fun x => by
      have : x ∈ {y | f y = some s} ↔ x ∈ ({a, b, e} : Set V) := by rw [he]
      simpa using this
    have one := h.par.d_add s
    rw [c.dJ_cen hx₀] at one
    obtain ⟨g, hg⟩ := demand E ab ae be
    have fin : ∀ A' B' : SimpleGraph V, (Side A' B' a b e ∨ Side A' B' b a e ∨ Side A' B' e a b ∨
        Side A' B' a e b ∨ Side A' B' b e a) → ∃ a b e, (∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = e) ∧
          a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ Side A' B' a b e := by
      rintro A' B' (k | k | k | k | k)
      · exact ⟨a, b, e, fib, ab, ae, be, k⟩
      · exact ⟨b, a, e, fun x => by rw [fib]; tauto, ab.symm, be, ae, k⟩
      · exact ⟨e, a, b, fun x => by rw [fib]; tauto, ae.symm, be.symm, ab, k⟩
      · exact ⟨a, e, b, fun x => by rw [fib]; tauto, ae, ab, be.symm, k⟩
      · exact ⟨b, e, a, fun x => by rw [fib]; tauto, be, ab.symm, ae.symm, k⟩
    by_cases sA : d A s = 1
    · refine ⟨g, fun _ _ A' B' k1 k2 k3 => ?_⟩
      obtain ⟨a, b, e, w1, w2, w3, w4, w5⟩ := fin A' B' (hg A' B' fun x hx => by
        have k := k3 x ((fib x).2 hx)
        refine ⟨fun hE => ⟨fun t => ((k.1 hE).1 t).2, fun t => ((k.1 hE).2 t).1⟩, k.2, ?_⟩
        by_cases hE : E x
        · by_cases t : g x
          · have := (k.1 hE).1 t; omega
          · have := (k.1 hE).2 t; omega
        · have := k.2 hE; omega)
      exact ⟨a, b, e, w1, w2, w3, w4, Or.inl ⟨by omega, by omega, w5⟩⟩
    · refine ⟨fun x => ¬ g x, fun _ _ A' B' k1 k2 k3 => ?_⟩
      obtain ⟨a, b, e, w1, w2, w3, w4, w5⟩ := fin B' A' (hg B' A' fun x hx => by
        have k := k3 x ((fib x).2 hx)
        refine ⟨fun hE => ⟨fun t => ((k.1 hE).2 (fun n => n t)).1, fun t => ((k.1 hE).1 t).2⟩,
          fun hE => (k.2 hE).symm, ?_⟩
        by_cases hE : E x
        · by_cases t : g x
          · have := (k.1 hE).2 (fun n => n t); omega
          · have := (k.1 hE).1 t; omega
        · have := k.2 hE; omega)
      exact ⟨a, b, e, w1, w2, w3, w4, Or.inr ⟨by omega, by omega, w5⟩⟩
  choose g hg using wish
  let W : V → Prop := fun x => ∃ s, f x = some s ∧ E x ∧ ¬ (g s x ↔ d A x = 2)
  let Z : Set (V × Bool) := {q | ∃ x, W x ∧ (Node G f).Reachable (x, false) q}
  have cl : ∀ p q, (Node G f).Adj p q → p ∈ Z → q ∈ Z := by
    rintro p q a ⟨x, h1, h2⟩
    exact ⟨x, h1, h2.trans a.reachable⟩
  have n2 : ∀ x s, f x = some s → ¬ Two G f x := fun x s hx =>
    not_two_of_three (c.fam.1 x s hx).1
  have exc : ∀ x s, f x = some s → E x → Exc G f A B (x, false) := by
    intro x s hx hE
    refine ⟨?_, ?_⟩
    · change Even (hd G f (J G f) x false)
      rw [(hd_not (n2 x s hx) _).1, c.dJ_leaf hx]; decide
    · change hd G f A x false ≠ hd G f B x false
      rw [(hd_not (n2 x s hx) _).1, (hd_not (n2 x s hx) _).1]
      exact hE
  have ev : ∀ p ∈ Z, Even (hd G f (J G f) p.1 p.2) := by
    rintro p ⟨x, ⟨s, hx, hE, _⟩, r⟩
    exact h.far _ _ r (exc x s hx hE)
  have h' := h.swap cl
  have h'' := h.symm.swap cl
  have a1 := h.swap_acyclic c cl ev acA
  have a2 := h.symm.swap_acyclic c cl ev acB
  refine serve_all G _ f rfl c.fam.1 _ _ ⟨⟨a1, h'.le_two c⟩, ⟨a2, h'.symm.le_two c⟩, h'.par.1,
    h'.par.2⟩ fun x s hx => ?_
  have dnot : ∀ v, ¬ Two G f v → (v, false) ∉ Z →
      d (swap Z A B h.par.left h.par.right cl) v = d A v ∧
      d (swap Z B A h.par.right h.par.left cl) v = d B v := by
    intro v n k
    constructor <;> rw [← (hd_not n _).1, hd_swap, if_neg k, (hd_not n _).1]
  have dyes : ∀ v, ¬ Two G f v → (v, false) ∈ Z →
      d (swap Z A B h.par.left h.par.right cl) v = d B v ∧
      d (swap Z B A h.par.right h.par.left cl) v = d A v := by
    intro v n k
    constructor <;> rw [← (hd_not n _).1, hd_swap, if_pos k, (hd_not n _).1]
  have ns : ¬ Two G f s := fun t => t.2.1 x hx
  have sZ : (s, false) ∉ Z := fun k => by
    have := ev _ k
    change Even (hd G f (J G f) s false) at this
    rw [(hd_not ns _).1, c.dJ_cen hx] at this
    exact absurd this (by decide)
  have ds := dnot s ns sZ
  refine hg s x hx _ _ ds.1 ds.2 fun y hy => ?_
  have ny := n2 y s hy
  have sum := h.par.d_add y
  rw [c.dJ_leaf hy] at sum
  constructor
  · intro hE
    have mem : (y, false) ∈ Z ↔ W y := by
      constructor
      · rintro ⟨z, ⟨t, hz, hEz, w⟩, r⟩
        have := h.uniq _ _ r (exc z t hz hEz) (exc y s hy hE)
        obtain rfl : z = y := congrArg Prod.fst this
        exact ⟨t, hz, hEz, w⟩
      · intro w
        exact ⟨y, w, Reachable.refl _⟩
    have Wy : W y ↔ ¬ (g s y ↔ d A y = 2) := by
      constructor
      · rintro ⟨t, ht, _, w⟩
        obtain rfl := Option.some_inj.1 (ht.symm.trans hy)
        exact w
      · intro w
        exact ⟨s, hy, hE, w⟩
    have hE' : d A y ≠ d B y := hE
    by_cases k : (y, false) ∈ Z
    · have w := Wy.1 (mem.1 k)
      rw [(dyes y ny k).1, (dyes y ny k).2]
      constructor
      · intro t
        have : ¬ d A y = 2 := fun e => w ⟨fun _ => e, fun _ => t⟩
        omega
      · intro t
        have : d A y = 2 := by
          by_contra e
          exact w ⟨fun k => absurd k t, fun k => absurd k e⟩
        omega
    · have w : g s y ↔ d A y = 2 := by
        by_contra w
        exact k (mem.2 (Wy.2 w))
      rw [(dnot y ny k).1, (dnot y ny k).2]
      constructor
      · intro t
        have := w.1 t
        omega
      · intro t
        have : ¬ d A y = 2 := fun e => t (w.2 e)
        omega
  · intro hE
    have hE' : d A y = d B y := not_not.1 hE
    by_cases k : (y, false) ∈ Z
    · rw [(dyes y ny k).1, (dyes y ny k).2]
      omega
    · rw [(dnot y ny k).1, (dnot y ny k).2]
      omega

/- Path covers -/

section Cover
omit [Fintype V]
variable {G : SimpleGraph V}

/-- A nonempty list in which consecutive vertices are adjacent.  In a cover, `Cov`, the vertices of
the lists are also distinct. -/
def Pth (G : SimpleGraph V) (l : List V) : Prop := l ≠ [] ∧ l.IsChain G.Adj

def Bad (G : SimpleGraph V) (l : List V) : Prop :=
  l.length = 1 ∨ (3 ≤ l.length ∧ ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, G.Adj x y)

theorem Pth.rev {l : List V} (h : Pth G l) : Pth G l.reverse := by
  refine ⟨by simpa using h.1, ?_⟩
  rw [List.isChain_reverse]
  exact h.2.imp fun _ _ k => k.symm

theorem Bad.rev {l : List V} (h : Bad G l) : Bad G l.reverse := by
  unfold Bad at h ⊢
  rw [List.length_reverse, List.head?_reverse, List.getLast?_reverse]
  exact h.imp id fun k => ⟨k.1, fun x hx y hy => (k.2 y hy x hx).symm⟩

theorem glue {y : V} {L R : List V} :
    (L.reverse ++ y :: R).IsChain G.Adj ↔ (y :: L).IsChain G.Adj ∧ (y :: R).IsChain G.Adj := by
  rw [List.isChain_split]
  refine and_congr_left fun _ => ?_
  rw [← List.reverse_cons, List.isChain_reverse]
  exact ⟨fun h => h.imp fun _ _ k => k.symm, fun h => h.imp fun _ _ k => k.symm⟩

theorem mem_head {l : List V} {x : V} (h : x ∈ l.head?) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp at h; simp [h]

theorem mem_last {l : List V} {x : V} (h : x ∈ l.getLast?) : x ∈ l := by
  have : x ∈ l.reverse.head? := by rwa [List.head?_reverse]
  simpa using mem_head this

theorem exists_last {l : List V} (h : l ≠ []) : ∃ x, x ∈ l.getLast? :=
  ⟨_, List.getLast?_eq_some_getLast h⟩

theorem last_append {l r : List V} (h : r ≠ []) : (l ++ r).getLast? = r.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

theorem last_cons {y : V} {r : List V} (h : r ≠ []) : (y :: r).getLast? = r.getLast? :=
  last_append (l := [y]) h

theorem head_rev_append {L r : List V} (h : L ≠ []) : (L.reverse ++ r).head? = L.getLast? := by
  rw [List.head?_append, List.head?_reverse, List.getLast?_eq_some_getLast h]
  rfl

open Classical in
noncomputable def bd (G : SimpleGraph V) (l : List V) : ℕ := if Bad G l then 1 else 0

theorem bd_bad {l : List V} (h : Bad G l) : bd G l = 1 := if_pos h
theorem bd_good {l : List V} (h : ¬ Bad G l) : bd G l = 0 := if_neg h
theorem bad_of_bd {l : List V} (h : 1 ≤ bd G l) : Bad G l := by
  by_contra k
  rw [bd_good k] at h
  omega

variable [Fintype V]

/-- The vertices of a family of lists. -/
def vs (M : Multiset (List V)) : Multiset V := (M.map fun l : List V => (l : Multiset V)).sum

omit [Fintype V] in
theorem vs_cons (a : List V) (M : Multiset (List V)) : vs (a ::ₘ M) = (a : Multiset V) + vs M := by
  simp [vs]

def Cov (G : SimpleGraph V) (M : Multiset (List V)) : Prop :=
  (∀ l ∈ M, Pth G l) ∧ vs M = Finset.univ.val

noncomputable def sc (G : SimpleGraph V) (M : Multiset (List V)) : ℕ := (M.map (bd G)).sum

omit [Fintype V] in
theorem sc_cons (a : List V) (M : Multiset (List V)) : sc G (a ::ₘ M) = bd G a + sc G M := by
  simp [sc]

/-- A cover with the fewest paths and, among those, the fewest bad ones. -/
def Opt (G : SimpleGraph V) (M : Multiset (List V)) : Prop :=
  Cov G M ∧ ∀ M', Cov G M' → M.card < M'.card ∨ (M.card = M'.card ∧ sc G M ≤ sc G M')

theorem exists_opt (G : SimpleGraph V) : ∃ M, Opt G M := by
  classical
  have h0 : Cov G (Finset.univ.val.map fun v => [v]) := by
    constructor
    · intro l hl
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hl
      exact ⟨by simp, by simp⟩
    · unfold vs
      rw [Multiset.map_map]
      exact Multiset.sum_map_singleton _
  have h1 : ∃ n, ∃ M, Cov G M ∧ M.card = n := ⟨_, _, h0, rfl⟩
  have h2 : ∃ k, ∃ M, Cov G M ∧ M.card = Nat.find h1 ∧ sc G M = k := by
    obtain ⟨M, a, b⟩ := Nat.find_spec h1
    exact ⟨_, M, a, b, rfl⟩
  obtain ⟨M, a, b, e⟩ := Nat.find_spec h2
  refine ⟨M, a, fun M' h' => ?_⟩
  have k1 : Nat.find h1 ≤ M'.card := Nat.find_min' h1 ⟨M', h', rfl⟩
  rcases lt_or_eq_of_le k1 with k | k
  · exact Or.inl (b ▸ k)
  · refine Or.inr ⟨b.trans k, ?_⟩
    rw [e]
    exact Nat.find_min' h2 ⟨M', h', k.symm, rfl⟩

variable {M : Multiset (List V)} {a b a' b' : List V}

theorem Cov.two (h : Cov G (a ::ₘ b ::ₘ M)) (ha : Pth G a') (hb : Pth G b')
    (e : (a' : Multiset V) + (b' : Multiset V) = (a : Multiset V) + (b : Multiset V)) :
    Cov G (a' ::ₘ b' ::ₘ M) := by
  refine ⟨fun l hl => ?_, ?_⟩
  · rcases Multiset.mem_cons.1 hl with rfl | hl
    · exact ha
    rcases Multiset.mem_cons.1 hl with rfl | hl
    · exact hb
    exact h.1 l (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hl))
  · rw [← h.2, vs_cons, vs_cons, vs_cons, vs_cons, ← add_assoc, ← add_assoc, e]

theorem Opt.two (h : Opt G (a ::ₘ b ::ₘ M)) (ha : Pth G a') (hb : Pth G b')
    (e : (a' : Multiset V) + (b' : Multiset V) = (a : Multiset V) + (b : Multiset V)) :
    bd G a + bd G b ≤ bd G a' + bd G b' ∧
      (bd G a' + bd G b' ≤ bd G a + bd G b → Opt G (a' ::ₘ b' ::ₘ M)) := by
  have k := h.1.two ha hb e
  have s1 := sc_cons (G := G) a (b ::ₘ M)
  have s2 := sc_cons (G := G) b M
  have s3 := sc_cons (G := G) a' (b' ::ₘ M)
  have s4 := sc_cons (G := G) b' M
  have c1 : (a ::ₘ b ::ₘ M).card = (a' ::ₘ b' ::ₘ M).card := by simp
  constructor
  · rcases h.2 _ k with m | m <;> omega
  · intro le
    refine ⟨k, fun M' h' => ?_⟩
    rcases h.2 M' h' with m | m
    · exact Or.inl (c1 ▸ m)
    · exact Or.inr ⟨c1 ▸ m.1, by omega⟩

theorem Opt.one (h : Opt G (a ::ₘ M)) (ha : Pth G a')
    (e : (a' : Multiset V) = (a : Multiset V)) :
    bd G a ≤ bd G a' ∧ (bd G a' ≤ bd G a → Opt G (a' ::ₘ M)) := by
  have k : Cov G (a' ::ₘ M) := by
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hl with rfl | hl
      · exact ha
      exact h.1.1 l (Multiset.mem_cons_of_mem hl)
    · rw [← h.1.2, vs_cons, vs_cons, e]
  have s1 := sc_cons (G := G) a M
  have s2 := sc_cons (G := G) a' M
  have c1 : (a ::ₘ M).card = (a' ::ₘ M).card := by simp
  constructor
  · rcases h.2 _ k with m | m <;> omega
  · intro le
    refine ⟨k, fun M' h' => ?_⟩
    rcases h.2 M' h' with m | m
    · exact Or.inl (c1 ▸ m)
    · exact Or.inr ⟨c1 ▸ m.1, by omega⟩

theorem Opt.no_merge (h : Opt G (a ::ₘ b ::ₘ M)) (ha : Pth G a')
    (e : (a' : Multiset V) = (a : Multiset V) + (b : Multiset V)) : False := by
  have k : Cov G (a' ::ₘ M) := by
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hl with rfl | hl
      · exact ha
      exact h.1.1 l (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hl))
    · rw [← h.1.2, vs_cons, vs_cons, vs_cons, e, add_assoc]
  have := h.2 _ k
  simp at this

theorem Cov.nodup (h : Cov G (a ::ₘ M)) : a.Nodup ∧ ∀ l ∈ M, ∀ v ∈ a, v ∉ l := by
  have n : (vs (a ::ₘ M)).Nodup := h.2 ▸ Finset.univ.nodup
  rw [vs_cons, Multiset.nodup_add] at n
  refine ⟨Multiset.coe_nodup.1 n.1, fun l hl v hv k => ?_⟩
  refine Multiset.disjoint_left.1 n.2.2 (Multiset.mem_coe.2 hv) ?_
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
  rw [vs_cons]
  exact Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 k))

theorem Cov.mem (h : Cov G M) (v : V) : ∃ l ∈ M, v ∈ l := by
  have k : v ∈ vs M := by rw [h.2]; exact Finset.mem_univ v
  clear h
  induction M using Multiset.induction_on with
  | empty => simp [vs] at k
  | cons a M ih =>
    rw [vs_cons, Multiset.mem_add] at k
    rcases k with k | k
    · exact ⟨a, Multiset.mem_cons_self _ _, Multiset.mem_coe.1 k⟩
    · obtain ⟨l, hl, hv⟩ := ih k
      exact ⟨l, Multiset.mem_cons_of_mem hl, hv⟩

theorem Opt.rotate {s t : List V} {x : V} (h : Opt G ((s ++ x :: t) ::ₘ M))
    (hb : Bad G (s ++ x :: t)) :
    Bad G (x :: t ++ s) ∧ Opt G ((x :: t ++ s) ::ₘ M) := by
  have hp := h.1.1 _ (Multiset.mem_cons_self _ _)
  by_cases hs : s = []
  · subst hs
    simpa using ⟨hb, h⟩
  have cl : ∀ u ∈ (s ++ x :: t).head?, ∀ v ∈ (s ++ x :: t).getLast?, G.Adj u v := by
    rcases hb with k | k
    · exfalso
      have := List.length_pos_iff.2 hs
      simp at k
      omega
    · exact k.2
  have c := List.isChain_append.1 hp.2
  have p : Pth G (x :: t ++ s) := by
    refine ⟨by simp, List.isChain_append.2 ⟨c.2.1, c.1, fun u hu v hv => (cl v ?_ u ?_).symm⟩⟩
    · rw [List.head?_append, Option.mem_def.1 hv]; rfl
    · rwa [last_append (by simp)]
  have e : ((x :: t ++ s : List V) : Multiset V) = ((s ++ x :: t : List V) : Multiset V) :=
    Multiset.coe_eq_coe.2 List.perm_append_comm
  have k := h.one p e
  have b : Bad G (x :: t ++ s) := bad_of_bd (by rw [← bd_bad hb]; exact k.1)
  exact ⟨b, k.2 (by rw [bd_bad b, bd_bad hb])⟩

theorem Opt.start (h : Opt G (a ::ₘ M)) (hb : Bad G a) {x : V} (hx : x ∈ a) :
    ∃ t, Bad G (x :: t) ∧ Opt G ((x :: t) ::ₘ M) ∧ ((x :: t : List V) : Multiset V) = a := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have := h.rotate hb
  exact ⟨t ++ s, this.1, this.2, Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := x :: t))⟩

/-- In an optimal cover no vertex of a bad path is adjacent to an end of another path. -/
theorem Opt.no_end (h : Opt G (a ::ₘ b ::ₘ M)) (hb : Bad G a) {x z : V} (hx : x ∈ a)
    (hz : z ∈ b.head? ∨ z ∈ b.getLast?) : ¬ G.Adj x z := by
  intro xz
  obtain ⟨t, _, o, e⟩ := h.start hb hx
  have pa := o.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := o.1.1 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  rcases hz with hz | hz
  · refine o.no_merge (a' := (x :: t).reverse ++ b) ⟨by simp, List.isChain_append.2
      ⟨pa.rev.2, pb.2, fun u hu v hv => ?_⟩⟩ ?_
    · rw [List.getLast?_reverse] at hu
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hu
      rw [Option.mem_def] at hv hz
      obtain rfl := Option.some_inj.1 (hz.symm.trans hv)
      exact hu ▸ xz
    · rw [← Multiset.coe_add, Multiset.coe_reverse]
  · refine o.no_merge (a' := b ++ x :: t) ⟨by simp, List.isChain_append.2
      ⟨pb.2, pa.2, fun u hu v hv => ?_⟩⟩ ?_
    · simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hv
      rw [Option.mem_def] at hu hz
      obtain rfl := Option.some_inj.1 (hz.symm.trans hu)
      exact hv ▸ xz.symm
    · rw [← Multiset.coe_add, add_comm]

def NC (G : SimpleGraph V) (U W : List V) : Prop := ∀ u ∈ U, ∀ e ∈ W.getLast?, ¬ G.Adj u e

theorem ms_glue (L R : List V) (y : V) : ((L.reverse ++ y :: R : List V) : Multiset V) =
    (L : Multiset V) + (y ::ₘ (R : Multiset V)) := by
  rw [← Multiset.coe_add, Multiset.coe_reverse, Multiset.cons_coe]

theorem Opt.exch {U W Z : List V} {x y : V} (h : Opt G ((x :: U) ::ₘ (W.reverse ++ y :: Z) ::ₘ M))
    (hb : Bad G (x :: U)) (xy : G.Adj x y) (hW : W ≠ []) (hZ : Z ≠ []) :
    Bad G W ∧ Opt G (W ::ₘ ((x :: U).reverse ++ y :: Z) ::ₘ M) ∧ NC G (x :: U) W ∧
      NC G (x :: U) Z := by
  have pa := h.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := h.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have c := glue.1 pb.2
  have n1 : NC G (x :: U) W := fun u hu e he => h.no_end hb hu (Or.inl (by
    rwa [head_rev_append hW]))
  have n2 : NC G (x :: U) Z := fun u hu e he => h.no_end hb hu (Or.inr (by
    rwa [last_append (by simp), last_cons hZ]))
  have pW : Pth G W := ⟨hW, c.1.tail⟩
  have pN : Pth G ((x :: U).reverse ++ y :: Z) :=
    ⟨by simp, glue.2 ⟨List.isChain_cons_cons.2 ⟨xy.symm, pa.2⟩, c.2⟩⟩
  have good : ¬ Bad G ((x :: U).reverse ++ y :: Z) := by
    rintro (k | ⟨_, k⟩)
    · have := List.length_pos_iff.2 hZ
      simp at k
      omega
    · obtain ⟨u, hu⟩ := exists_last (l := x :: U) (by simp)
      obtain ⟨e, he⟩ := exists_last hZ
      refine n2 u (mem_last hu) e he (k u ?_ e ?_)
      · rwa [head_rev_append (by simp)]
      · rwa [last_append (by simp), last_cons hZ]
  have e : (W : Multiset V) + (((x :: U).reverse ++ y :: Z : List V) : Multiset V) =
      ((x :: U : List V) : Multiset V) + ((W.reverse ++ y :: Z : List V) : Multiset V) := by
    rw [ms_glue, ms_glue]
    abel
  have k := h.two pW pN e
  rw [bd_bad hb, bd_good good] at k
  have bW : Bad G W := bad_of_bd (by omega)
  refine ⟨bW, k.2 ?_, n1, n2⟩
  rw [bd_bad bW]
  omega

theorem Opt.rev_second (h : Opt G (a ::ₘ b ::ₘ M)) : Opt G (a ::ₘ b.reverse ::ₘ M) := by
  have pa := h.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := h.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  refine (h.two pa pb.rev (by rw [Multiset.coe_reverse])).2 ?_
  have : bd G b.reverse ≤ bd G b := by
    by_cases k : Bad G b.reverse
    · have := k.rev
      rw [List.reverse_reverse] at this
      rw [bd_bad k, bd_bad this]
    · rw [bd_good k]
      omega
  omega

theorem rev_glue (L R : List V) (y : V) :
    (L.reverse ++ y :: R).reverse = R.reverse ++ y :: L := by simp

/-- If a bad path of an optimal cover is adjacent to a vertex `y` of another path, then `y` is not
an end of that path, its two parts `L` and `R` beside `y` are bad, and each of them can change
places with the bad path. -/
theorem Opt.arms {L R : List V} {x y : V} (h : Opt G (a ::ₘ (L.reverse ++ y :: R) ::ₘ M))
    (hb : Bad G a) (hx : x ∈ a) (xy : G.Adj x y) :
    ∃ A : List V, (A : Multiset V) = a ∧ L ≠ [] ∧ R ≠ [] ∧ Bad G L ∧ Bad G R ∧
      Opt G (L ::ₘ (A.reverse ++ y :: R) ::ₘ M) ∧ Opt G (R ::ₘ (A.reverse ++ y :: L) ::ₘ M) ∧
      NC G A L ∧ NC G A R ∧ NC G L A ∧ NC G L R ∧ NC G R A ∧ NC G R L := by
  have hL : L ≠ [] := by
    rintro rfl
    exact h.no_end hb hx (Or.inl (by simp)) xy
  have hR : R ≠ [] := by
    rintro rfl
    exact h.no_end hb hx (Or.inr (by simp)) xy
  obtain ⟨U, bU, oU, eU⟩ := h.start hb hx
  obtain ⟨b1, o1, n1, n2⟩ := oU.exch bU xy hL hR
  have oU' := oU.rev_second
  rw [rev_glue] at oU'
  obtain ⟨b2, o2, -, -⟩ := oU'.exch bU xy hR hL
  have hA : x :: U ≠ [] := by simp
  refine ⟨x :: U, eU, hL, hR, b1, b2, o1, o2, n1, n2, ?_, ?_, ?_, ?_⟩
  · exact fun u hu e he => o1.no_end b1 hu (Or.inl (by rwa [head_rev_append hA]))
  · exact fun u hu e he => o1.no_end b1 hu (Or.inr (by rwa [last_append (by simp), last_cons hR]))
  · exact fun u hu e he => o2.no_end b2 hu (Or.inl (by rwa [head_rev_append hA]))
  · exact fun u hu e he => o2.no_end b2 hu (Or.inr (by rwa [last_append (by simp), last_cons hL]))

/-- Let an optimal cover contain a bad path `a` and the path `L.reverse ++ y :: R`, with `R` nonempty
and `NC G L R`.  If a vertex of `a` is adjacent to a vertex `z` of `L`, then `z` is adjacent to `y`
and `L` has at least two vertices. -/
theorem Opt.touch {L R : List V} {x y z : V} (h : Opt G (a ::ₘ (L.reverse ++ y :: R) ::ₘ M))
    (hb : Bad G a) (hx : x ∈ a) (hz : z ∈ L) (xz : G.Adj x z) (hR : R ≠ []) (nc : NC G L R) :
    G.Adj z y ∧ 2 ≤ L.length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
  have e : (s ++ z :: t).reverse ++ y :: R = t.reverse ++ z :: (s.reverse ++ y :: R) := by simp
  have c := glue.1 (h.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).2
  rw [e] at h
  obtain ⟨A, -, ht, -, -, b2, -⟩ := h.arms hb hx xz
  have hs : s = [] := by
    by_contra hs
    obtain ⟨w, hw⟩ := exists_last hs
    obtain ⟨r, hr⟩ := exists_last hR
    rcases b2 with k | ⟨_, k⟩
    · have := List.length_pos_iff.2 hR
      simp at k
      omega
    · refine nc w (List.mem_append_left _ (mem_last hw)) r hr (k w ?_ r ?_)
      · rwa [head_rev_append hs]
      · rwa [last_append (by simp), last_cons hR]
  subst hs
  refine ⟨((List.isChain_cons_cons.1 c.1).1).symm, ?_⟩
  have := List.length_pos_iff.2 ht
  simp
  omega

end Cover

/- In a 5-regular graph, bad paths in an optimal cover fill their components -/

section Pieces
open Classical in
def Arm (G : SimpleGraph V) (C : Finset V) (Bs : Finset (Finset V)) (D : Finset V)
    (P : List V) : Prop :=
  ∃ y ∈ C, ∃ L R : List V, L ≠ [] ∧ R ≠ [] ∧ D = L.toFinset ∧ R.toFinset ∈ Bs ∧ NC G L R ∧
    NC G R L ∧ (P = L.reverse ++ y :: R ∨ P = R.reverse ++ y :: L)

open Classical in
structure St (G : SimpleGraph V) (C : Finset V) (Bs : Finset (Finset V))
    (T : Multiset (List V)) : Prop where
  wit : ∀ B ∈ Bs, ∃ (A : List V) (J : Multiset (List V)), A.toFinset = B ∧ Bad G A ∧
    Opt G (A ::ₘ (J + T)) ∧ (∀ P ∈ J, ∃ D ∈ Bs, Arm G C Bs D P) ∧
    ∀ D ∈ Bs, D ≠ B → ∃ P ∈ J, Arm G C Bs D P
  out : ∀ B ∈ Bs, ∃ x ∈ B, ∃ y ∉ B, G.Adj x y
  cnt : 2 * C.card + 1 ≤ Bs.card

variable {G : SimpleGraph V} {C : Finset V} {Bs : Finset (Finset V)} {T : Multiset (List V)}

theorem Arm.mono {C' : Finset V} {Bs' : Finset (Finset V)} (hC : C ⊆ C') (hB : Bs ⊆ Bs')
    {D : Finset V} {P : List V} (h : Arm G C Bs D P) : Arm G C' Bs' D P := by
  obtain ⟨y, hy, L, R, h1, h2, h3, h4, h5⟩ := h
  exact ⟨y, hC hy, L, R, h1, h2, h3, hB h4, h5⟩

theorem Arm.sub {D : Finset V} {P : List V} (h : Arm G C Bs D P) : ∀ v ∈ D, v ∈ P := by
  classical
  obtain ⟨y, hy, L, R, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro v hv
  rw [h3, List.mem_toFinset] at hv
  rcases h7 with rfl | rfl <;> simp [hv]

theorem mem_of_coe {a b : List V} (h : (a : Multiset V) = b) (v : V) : v ∈ a ↔ v ∈ b := by
  rw [← Multiset.mem_coe, h, Multiset.mem_coe]

theorem St.step {P : List V} (h : St G C Bs (P ::ₘ T)) {B : Finset V} (hB : B ∈ Bs) {x y : V}
    (hx : x ∈ B) (hy : y ∈ P) (xy : G.Adj x y) : ∃ C' Bs', St G C' Bs' T := by
  classical
  obtain ⟨A₀, J, eA, bA, oA, aJ, aD⟩ := h.wit B hB
  have sw : ∀ (A : List V) (J : Multiset (List V)), A ::ₘ (J + P ::ₘ T) = A ::ₘ P ::ₘ (J + T) :=
    fun A J => by rw [Multiset.add_cons]
  have sw' : ∀ (A : List V) (J : Multiset (List V)), A ::ₘ (J + P ::ₘ T) = A ::ₘ ((P ::ₘ J) + T) :=
    fun A J => by rw [Multiset.add_cons, Multiset.cons_add]
  rw [sw] at oA
  have nd := oA.1.nodup
  have ndP : P.Nodup := by
    rw [Multiset.cons_swap] at oA
    exact oA.1.nodup.1
  obtain ⟨s, R, rfl⟩ := List.append_of_mem hy
  obtain ⟨L, rfl⟩ : ∃ L : List V, s = L.reverse := ⟨s.reverse, by simp⟩
  have hx' : x ∈ A₀ := by rw [← List.mem_toFinset, eA]; exact hx
  obtain ⟨A, eAA, nL, nR, bL, bR, oL, oR, n1, n2, n3, n4, n5, n6⟩ := oA.arms bA hx' xy
  have tA : A.toFinset = B := by
    rw [← eA]
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, mem_of_coe eAA]
  have nA : A ≠ [] := by
    rintro rfl
    rw [← tA] at hx
    simp at hx
  -- the two new pieces are new and distinct
  have inP : ∀ D ∈ Bs, ∀ v ∈ D, v ∉ L.reverse ++ y :: R := by
    intro D hD v hv k
    by_cases e : D = B
    · subst e
      rw [← eA, List.mem_toFinset] at hv
      exact nd.2 _ (Multiset.mem_cons_self _ _) v hv k
    · obtain ⟨P', hP', arm⟩ := aD D hD e
      have o := oA
      rw [Multiset.cons_swap] at o
      exact o.1.nodup.2 P' (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inl hP'))) v k
        (arm.sub v hv)
  have newL : L.toFinset ∉ Bs := fun k => by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nL
    exact inP _ k v (List.mem_toFinset.2 hv) (by simp [hv])
  have newR : R.toFinset ∉ Bs := fun k => by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nR
    exact inP _ k v (List.mem_toFinset.2 hv) (by simp [hv])
  rw [List.nodup_append] at ndP
  have LR : L.toFinset ≠ R.toFinset := fun k => by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nL
    have : v ∈ R := by rw [← List.mem_toFinset, ← k]; exact List.mem_toFinset.2 hv
    exact ndP.2.2 v (List.mem_reverse.2 hv) v (List.mem_cons_of_mem _ this) rfl
  have yL : y ∉ L := fun k => ndP.2.2 y (List.mem_reverse.2 k) y List.mem_cons_self rfl
  have yR : y ∉ R := (List.nodup_cons.1 ndP.2.1).1
  have cP := glue.1 (oA.1.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).2
  have outArm : ∀ L : List V, L ≠ [] → (y :: L).IsChain G.Adj → y ∉ L →
      ∃ x ∈ L.toFinset, ∃ y ∉ L.toFinset, G.Adj x y := by
    intro L nL c yL
    cases L with
    | nil => exact absurd rfl nL
    | cons z t =>
      exact ⟨z, by simp, y, fun k => yL (List.mem_toFinset.1 k), (List.isChain_cons_cons.1 c).1.symm⟩
  let C' := insert y C
  let Bs' := insert L.toFinset (insert R.toFinset Bs)
  have sC : C ⊆ C' := Finset.subset_insert _ _
  have sB : Bs ⊆ Bs' := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have yC : y ∈ C' := Finset.mem_insert_self _ _
  have mL : L.toFinset ∈ Bs' := Finset.mem_insert_self _ _
  have mR : R.toFinset ∈ Bs' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mB : B ∈ Bs' := sB hB
  have cases' : ∀ D ∈ Bs', D = L.toFinset ∨ D = R.toFinset ∨ D ∈ Bs := fun D hD => by
    simpa [Bs'] using hD
  -- the witness for a new piece
  have new : ∀ L R : List V, L ≠ [] → R ≠ [] → Bad G L → R.toFinset ∈ Bs' →
      (∀ D ∈ Bs', D = L.toFinset ∨ D = R.toFinset ∨ D ∈ Bs) → NC G A R → NC G R A →
      Opt G (L ::ₘ (A.reverse ++ y :: R) ::ₘ (J + T)) →
      ∃ (A : List V) (J : Multiset (List V)), A.toFinset = L.toFinset ∧ Bad G A ∧
        Opt G (A ::ₘ (J + T)) ∧ (∀ P ∈ J, ∃ D ∈ Bs', Arm G C' Bs' D P) ∧
        ∀ D ∈ Bs', D ≠ L.toFinset → ∃ P ∈ J, Arm G C' Bs' D P := by
    intro L R nL nR bL mR cs k1 k2 o
    have a1 : Arm G C' Bs' B (A.reverse ++ y :: R) :=
      ⟨y, yC, A, R, nA, nR, tA.symm, mR, k1, k2, Or.inl rfl⟩
    have a2 : Arm G C' Bs' R.toFinset (A.reverse ++ y :: R) :=
      ⟨y, yC, R, A, nR, nA, rfl, tA ▸ mB, k2, k1, Or.inr rfl⟩
    refine ⟨L, (A.reverse ++ y :: R) ::ₘ J, rfl, bL, by rwa [Multiset.cons_add], ?_, ?_⟩
    · intro P hP
      rcases Multiset.mem_cons.1 hP with rfl | hP
      · exact ⟨B, mB, a1⟩
      · obtain ⟨D, hD, a⟩ := aJ P hP
        exact ⟨D, sB hD, a.mono sC sB⟩
    · intro D hD ne
      rcases cs D hD with e | rfl | hD
      · exact absurd e ne
      · exact ⟨_, Multiset.mem_cons_self _ _, a2⟩
      · by_cases e : D = B
        · subst e
          exact ⟨_, Multiset.mem_cons_self _ _, a1⟩
        · obtain ⟨P', hP', a⟩ := aD D hD e
          exact ⟨P', Multiset.mem_cons_of_mem hP', a.mono sC sB⟩
  refine ⟨C', Bs', ?_, ?_, ?_⟩
  · intro D hD
    rcases cases' D hD with rfl | rfl | hD
    · exact new L R nL nR bL mR cases' n2 n5 oL
    · exact new R L nR nL bR mL (fun D hD => by have := cases' D hD; tauto) n1 n3 oR
    · obtain ⟨A₁, J₁, e₁, b₁, o₁, a₁, d₁⟩ := h.wit D hD
      rw [sw'] at o₁
      have aL : Arm G C' Bs' L.toFinset (L.reverse ++ y :: R) :=
        ⟨y, yC, L, R, nL, nR, rfl, mR, n4, n6, Or.inl rfl⟩
      have aR : Arm G C' Bs' R.toFinset (L.reverse ++ y :: R) :=
        ⟨y, yC, R, L, nR, nL, rfl, mL, n6, n4, Or.inr rfl⟩
      refine ⟨A₁, _, e₁, b₁, o₁, ?_, ?_⟩
      · intro P hP
        rcases Multiset.mem_cons.1 hP with rfl | hP
        · exact ⟨_, mL, aL⟩
        · obtain ⟨D', hD', a⟩ := a₁ P hP
          exact ⟨D', sB hD', a.mono sC sB⟩
      · intro D' hD' ne
        rcases cases' D' hD' with rfl | rfl | hD'
        · exact ⟨_, Multiset.mem_cons_self _ _, aL⟩
        · exact ⟨_, Multiset.mem_cons_self _ _, aR⟩
        · obtain ⟨P', hP', a⟩ := d₁ D' hD' ne
          exact ⟨P', Multiset.mem_cons_of_mem hP', a.mono sC sB⟩
  · intro D hD
    rcases cases' D hD with rfl | rfl | hD
    · exact outArm L nL cP.1 yL
    · exact outArm R nR cP.2 yR
    · exact h.out D hD
  · have c1 : C'.card ≤ C.card + 1 := Finset.card_insert_le _ _
    have c2 : Bs'.card = Bs.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem newR]
      rw [Finset.mem_insert, not_or]
      exact ⟨LR, newL⟩
    have := h.cnt
    omega

/-- If no piece is adjacent to a path of the rest and `xy` is an edge that leaves a piece at `x`,
then `x` is adjacent to a vertex `c` of `C`, and `c = y` or the piece has at least two vertices.
-/
theorem St.to_centre (h : St G C Bs T) (no : ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y)
    {B : Finset V} (hB : B ∈ Bs) {x y : V} (hx : x ∈ B) (hy : y ∉ B) (xy : G.Adj x y) :
    ∃ c ∈ C, G.Adj x c ∧ (c = y ∨ 2 ≤ B.card) := by
  classical
  obtain ⟨A, J, eA, bA, oA, aJ, -⟩ := h.wit B hB
  obtain ⟨P, hP, yP⟩ := oA.1.mem y
  rcases Multiset.mem_cons.1 hP with rfl | hP
  · exact absurd (by rw [← eA]; exact List.mem_toFinset.2 yP) hy
  rcases Multiset.mem_add.1 hP with hP | hP
  swap
  · exact absurd xy (no B hB x hx P hP y yP)
  obtain ⟨D, hD, c, hc, L, R, nL, nR, eD, mR, n1, n2, eP⟩ := aJ P hP
  have pos : y = c ∨ y ∈ L ∨ y ∈ R := by
    rcases eP with rfl | rfl <;> simp at yP <;> tauto
  rcases pos with rfl | pos
  · exact ⟨y, hc, xy, Or.inl rfl⟩
  obtain ⟨E, hE, yE⟩ : ∃ E ∈ Bs, y ∈ E := by
    rcases pos with k | k
    · exact ⟨D, hD, by rw [eD]; exact List.mem_toFinset.2 k⟩
    · exact ⟨_, mR, List.mem_toFinset.2 k⟩
  have BE : B ≠ E := fun e => hy (e ▸ yE)
  obtain ⟨A', J', eA', bA', oA', -, aD'⟩ := h.wit E hE
  obtain ⟨P', hP', c', hc', L', R', nL', nR', eB, mR', n1', n2', eP'⟩ := aD' B hB BE
  obtain ⟨J'', rfl⟩ := Multiset.exists_cons_of_mem hP'
  rw [Multiset.cons_add] at oA'
  have o : Opt G (A' ::ₘ (L'.reverse ++ c' :: R') ::ₘ (J'' + T)) := by
    rcases eP' with rfl | rfl
    · exact oA'
    · have := oA'.rev_second
      rwa [rev_glue] at this
  have xL : x ∈ L' := by rw [eB] at hx; exact List.mem_toFinset.1 hx
  have yA : y ∈ A' := by rw [← eA'] at yE; exact List.mem_toFinset.1 yE
  have k := o.touch bA' yA xL xy.symm nR' n1'
  refine ⟨c', hc', k.1, Or.inr ?_⟩
  have nd : L'.Nodup := by
    have o' := o
    rw [Multiset.cons_swap] at o'
    have := (List.nodup_append.1 o'.1.nodup.1).1
    exact List.nodup_reverse.1 this
  rw [eB, List.toFinset_card_of_nodup nd]
  exact k.2

omit [Fintype V] in
theorem next_unique {w : V} {r r' : List V} : ∀ s s' : List V, (s ++ w :: r).Nodup →
    s ++ w :: r = s' ++ w :: r' → r = r' := by
  intro s
  induction s with
  | nil =>
    intro s' n e
    cases s' with
    | nil => exact (List.cons.inj e).2
    | cons b s' =>
      have h := (List.cons.inj e).2
      refine absurd ?_ (List.nodup_cons.1 n).1
      rw [h]; simp
  | cons a s ih =>
    intro s' n e
    cases s' with
    | nil =>
      have h1 := (List.cons.inj e).1
      refine absurd ?_ (List.nodup_cons.1 n).1
      rw [h1]; simp
    | cons b s' => exact ih s' (List.nodup_cons.1 n).2 (List.cons.inj e).2

/-- If all neighbours of the first vertex of a bad path of an optimal cover lie on it, and the last
vertex has the same degree, then all neighbours of the last vertex lie on it. -/
theorem Opt.full_last {M : Multiset (List V)} {A : List V} {x y : V} (h : Opt G (A ::ₘ M))
    (hb : Bad G A) (hx : x ∈ A.head?) (hy : y ∈ A.getLast?) (deg : d G x = d G y)
    (full : ∀ v, G.Adj x v → v ∈ A) : ∀ v, G.Adj y v → v ∈ A := by
  classical
  have nd := h.1.nodup.1
  have pA := h.1.1 _ (Multiset.mem_cons_self _ _)
  have key : (G.neighborFinset x).card ≤ ((G.neighborFinset y).filter (· ∈ A)).card := by
    refine Finset.card_le_card_of_forall_subsingleton
      (fun z w => ∃ s t, A = s ++ w :: z :: t) ?_ ?_
    · intro z hz
      rw [G.mem_neighborFinset] at hz
      have zA := full z hz
      obtain ⟨s, t, rfl⟩ := List.append_of_mem zA
      have hs : s ≠ [] := by
        rintro rfl
        simp at hx
        exact hz.ne hx.symm
      obtain ⟨w, hw⟩ := exists_last hs
      obtain ⟨s', rfl⟩ : ∃ s', s = s' ++ [w] :=
        ⟨s.dropLast, (List.dropLast_append_getLast? w hw).symm⟩
      refine ⟨w, ?_, s', t, by simp⟩
      rw [Finset.mem_filter, G.mem_neighborFinset]
      refine ⟨?_, by simp⟩
      have c := List.isChain_append.1 pA.2
      -- reverse the part before `z`
      have p : Pth G ((s' ++ [w]).reverse ++ z :: t) := by
        refine ⟨by simp, List.isChain_append.2 ⟨(Pth.rev ⟨hs, c.1⟩).2, c.2.1, fun u hu v hv => ?_⟩⟩
        rw [List.getLast?_reverse] at hu
        rw [List.head?_append, Option.mem_def.1 hu] at hx
        simp at hx hv
        subst hx hv
        exact hz
      have k := h.one p (by rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_reverse])
      rcases bad_of_bd (l := (s' ++ [w]).reverse ++ z :: t) (by rw [← bd_bad hb]; exact k.1) with b | ⟨_, b⟩
      · simp at b
      · refine (b w ?_ y ?_).symm
        · rwa [head_rev_append hs]
        · rwa [last_append (by simp), ← last_append (l := s' ++ [w]) (by simp)]
    · rintro w - z ⟨-, s, t, e⟩ z' ⟨-, s', t', e'⟩
      have n := nd
      rw [e] at n
      have := next_unique _ _ n (e.symm.trans e')
      exact (List.cons.inj this).1
  have cN : ∀ v, (G.neighborFinset v).card = d G v := fun v => by
    unfold d
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
  rw [cN, deg, ← cN] at key
  have e := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) key
  intro v hv
  have : v ∈ (G.neighborFinset y).filter (· ∈ A) := by
    rw [e]; exact (G.mem_neighborFinset y v).2 hv
  exact (Finset.mem_filter.1 this).2

/-- In a regular graph and an optimal cover, either every vertex of a bad path has a neighbour
outside it, or none has. -/
theorem Opt.full {k : ℕ} (reg : ∀ v, d G v = k) {M : Multiset (List V)} {A : List V}
    (h : Opt G (A ::ₘ M)) (hb : Bad G A) {x : V} (hx : x ∈ A) (full : ∀ v, G.Adj x v → v ∈ A) :
    ∀ y ∈ A, ∀ v, G.Adj y v → v ∈ A := by
  have deg : ∀ u v, d G u = d G v := fun u v => (reg u).trans (reg v).symm
  -- from a vertex to all earlier ones
  have back : ∀ (s t : List V) (z : V), A = s ++ z :: t → (∀ v, G.Adj z v → v ∈ A) →
      ∀ y ∈ s, ∀ v, G.Adj y v → v ∈ A := by
    intro s
    induction s using List.reverseRecOn with
    | nil => intro t z _ _ y hy; simp at hy
    | append_singleton s w ih =>
      intro t z e fz
      have fw : ∀ v, G.Adj w v → v ∈ A := by
        have h' := h
        have hb' := hb
        rw [e] at h' hb'
        obtain ⟨b, o⟩ := h'.rotate hb'
        have same : ∀ v, v ∈ z :: t ++ (s ++ [w]) ↔ v ∈ A := fun v => by
          rw [e]; simp only [List.mem_append, List.mem_cons]; tauto
        have := o.full_last b (x := z) (y := w) (by simp) (by
          rw [last_append (by simp), last_append (by simp)]; simp) (deg _ _)
          fun v hv => (same v).2 (fz v hv)
        exact fun v hv => (same v).1 (this v hv)
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ih (z :: t) w (by rw [e]; simp) fw y hy
      · simp at hy
        exact hy ▸ fw
  obtain ⟨s, t, e⟩ := List.append_of_mem hx
  -- the first vertex, then the last, then all
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil (h.1.1 _ (Multiset.mem_cons_self _ _)).1
  have fa : ∀ v, G.Adj a v → v ∈ a :: A' := by
    cases s with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact full
    | cons b s =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact back _ t x e full a (by simp)
  obtain ⟨l, hl⟩ := exists_last (l := a :: A') (by simp)
  have fl := h.full_last hb (x := a) (by simp) hl (deg _ _) fa
  have el : a :: A' = (a :: A').dropLast ++ [l] := (List.dropLast_append_getLast? l hl).symm
  intro y hy
  rw [el] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact back _ [] l el fl y hy
  · simp at hy
    exact hy ▸ fl

/-- The counting contradiction. -/
theorem St.false (five : ∀ v, d G v = 5) (h : St G C Bs T)
    (no : ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y) : False := by
  classical
  have cN : ∀ v, (G.neighborFinset v).card = 5 := fun v => by
    rw [← five v]
    unfold d
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
  -- at least three edges from every piece to `C`
  have three : ∀ B ∈ Bs, 3 ≤ ∑ x ∈ B, (C.bipartiteAbove G.Adj x).card := by
    intro B hB
    obtain ⟨A, J, eA, bA, oA, -, -⟩ := h.wit B hB
    have nd := oA.1.nodup.1
    obtain ⟨x₀, hx₀, y₀, hy₀, a₀⟩ := h.out B hB
    have out : ∀ x ∈ B, ∃ y ∉ B, G.Adj x y := by
      intro x hx
      by_contra k
      push_neg at k
      have mA : ∀ v, v ∈ A ↔ v ∈ B := fun v => by rw [← eA, List.mem_toFinset]
      exact hy₀ ((mA y₀).1 (oA.full five bA ((mA x).2 hx)
        (fun v hv => (mA v).2 (by_contra fun n => k v n hv)) x₀ ((mA x₀).2 hx₀) y₀ a₀))
    rcases bA with one | ⟨len, -⟩
    · have c1 : B.card = 1 := by rw [← eA, List.toFinset_card_of_nodup nd, one]
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 c1
      rw [Finset.sum_singleton]
      have : G.neighborFinset x ⊆ C.bipartiteAbove G.Adj x := by
        intro y hy
        rw [G.mem_neighborFinset] at hy
        obtain ⟨c, hc, -, k⟩ := h.to_centre no hB (Finset.mem_singleton_self x)
          (fun k => hy.ne (Finset.mem_singleton.1 k).symm) hy
        rcases k with rfl | k
        · exact (Finset.mem_bipartiteAbove _).2 ⟨hc, hy⟩
        · rw [c1] at k
          omega
      have := Finset.card_le_card this
      rw [cN] at this
      omega
    · have c3 : 3 ≤ B.card := by rw [← eA, List.toFinset_card_of_nodup nd]; exact len
      calc 3 ≤ B.card := c3
        _ = ∑ _x ∈ B, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          obtain ⟨y, hy, a⟩ := out x hx
          obtain ⟨c, hc, k, -⟩ := h.to_centre no hB hx hy a
          exact Finset.card_pos.2 ⟨c, (Finset.mem_bipartiteAbove _).2 ⟨hc, k⟩⟩
  have dis : (Bs : Set (Finset V)).PairwiseDisjoint id := by
    intro B hB D hD ne
    refine Finset.disjoint_left.2 fun v (hv : v ∈ B) (hv' : v ∈ D) => ?_
    obtain ⟨A, J, eA, -, oA, -, aD⟩ := h.wit B hB
    obtain ⟨P, hP, a⟩ := aD D hD ne.symm
    rw [← eA, List.mem_toFinset] at hv
    exact oA.1.nodup.2 P (Multiset.mem_add.2 (Or.inl hP)) v hv (a.sub v hv')
  have lower : 3 * Bs.card ≤ ∑ x ∈ Bs.biUnion id, (C.bipartiteAbove G.Adj x).card := by
    rw [Finset.sum_biUnion dis, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum three
  have upper : ∑ x ∈ Bs.biUnion id, (C.bipartiteAbove G.Adj x).card ≤ 5 * C.card := by
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← cN c]
    refine Finset.card_le_card fun x hx => ?_
    rw [G.mem_neighborFinset]
    exact ((Finset.mem_bipartiteBelow _).1 hx).2.symm
  have := h.cnt
  omega

theorem St.no (five : ∀ v, d G v = 5) (n : ℕ) : ∀ (C : Finset V) (Bs : Finset (Finset V))
    (T : Multiset (List V)), T.card = n → St G C Bs T → False := by
  induction n with
  | zero =>
    intro C Bs T hT h
    obtain rfl := Multiset.card_eq_zero.1 hT
    exact h.false five fun _ _ _ _ P hP => absurd hP (Multiset.notMem_zero P)
  | succ n ih =>
    intro C Bs T hT h
    refine h.false five fun B hB x hx P hP y hy xy => ?_
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hP
    obtain ⟨C', Bs', h'⟩ := h.step hB hx hy xy
    exact ih C' Bs' T' (by simpa using hT) h'

/-- In an optimal cover of a 5-regular graph a bad path fills its component. -/
theorem Opt.closed (five : ∀ v, d G v = 5) {M : Multiset (List V)} {A : List V}
    (h : Opt G (A ::ₘ M)) (hb : Bad G A) : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A := by
  classical
  intro x hx y xy
  by_contra k
  refine St.no five _ ∅ {A.toFinset} M rfl ⟨?_, ?_, by simp⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.1 hB
    exact ⟨A, 0, rfl, hb, by simpa using h, fun P hP => absurd hP (Multiset.notMem_zero P),
      fun D hD ne => absurd (Finset.mem_singleton.1 hD) ne⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.1 hB
    exact ⟨x, List.mem_toFinset.2 hx, y, fun m => k (List.mem_toFinset.1 m), xy⟩

end Pieces

/- From lists to a graph -/

section Lists

def pg : List V → SimpleGraph V
  | [] => ⊥
  | [_] => ⊥
  | a :: b :: l => pg (b :: l) ⊔ edge a b

variable {G : SimpleGraph V}

theorem pg_le : ∀ l : List V, l.IsChain G.Adj → pg l ≤ G
  | [], _ => bot_le
  | [_], _ => bot_le
  | a :: b :: l, h => by
    have k := List.isChain_cons_cons.1 h
    refine sup_le (pg_le (b :: l) k.2) fun x y e => ?_
    rcases (edge_iff k.1.ne).1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact k.1
    · exact k.1.symm

theorem pg_adj : ∀ (s : List V) {t : List V} {u w : V}, (s ++ u :: w :: t).Nodup →
    (pg (s ++ u :: w :: t)).Adj u w
  | [], t, u, w, h => by
    have : u ≠ w := by
      rintro rfl
      simp at h
    exact Or.inr ((edge_iff this).2 (Or.inl ⟨rfl, rfl⟩))
  | [a], t, u, w, h => Or.inl (pg_adj [] (List.nodup_cons.1 h).2)
  | a :: b :: s, t, u, w, h => Or.inl (pg_adj (b :: s) (List.nodup_cons.1 h).2)

theorem add_path {F : SimpleGraph V} (hF : IsLinearForest F) : ∀ l : List V, l.Nodup →
    (∀ v ∈ l, d F v = 0) → IsLinearForest (F ⊔ pg l) ∧ (∀ v ∉ l, d (F ⊔ pg l) v = d F v) ∧
      (∀ x ∈ l.head?, d (F ⊔ pg l) x ≤ 1) ∧ ∀ x ∈ l.getLast?, d (F ⊔ pg l) x ≤ 1
  | [], _, _ => by
    simp only [pg, sup_bot_eq]
    exact ⟨hF, by simp, by simp, by simp⟩
  | [a], _, h0 => by
    have := h0 a (by simp)
    simp only [pg, sup_bot_eq]
    exact ⟨hF, by simp, by simp [this], by simp [this]⟩
  | a :: b :: l, nd, h0 => by
    have nd' := List.nodup_cons.1 nd
    obtain ⟨h1, h2, h3, h4⟩ := add_path hF (b :: l) nd'.2 fun v hv =>
      h0 v (List.mem_cons_of_mem _ hv)
    have ab : a ≠ b := by
      rintro rfl
      exact nd'.1 (by simp)
    have ea : d (F ⊔ pg (b :: l)) a = 0 := (h2 a nd'.1).trans (h0 a (by simp))
    have hb := h3 b (by simp)
    have e : F ⊔ pg (a :: b :: l) = F ⊔ pg (b :: l) ⊔ edge a b := (sup_assoc _ _ _).symm
    rw [e]
    refine ⟨lf_sup ab h1 (by omega) hb fun r => ?_, fun v hv => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := reach_pos ab r
      omega
    · rw [List.mem_cons, not_or] at hv
      have vb : v ≠ b := by
        rintro rfl
        exact hv.2 (by simp)
      rw [d_sup_of_ne _ ab hv.1 vb, h2 v hv.2]
    · simp at hx
      subst hx
      have := d_sup_le (F ⊔ pg (b :: l)) ab a
      omega
    · rw [List.getLast?_cons_cons] at hx
      by_cases xb : x = b
      · subst xb
        cases l with
        | nil =>
          have k : d (F ⊔ pg [x]) x = 0 := by
            simp only [pg, sup_bot_eq]
            exact h0 x (by simp)
          have := d_sup_le (F ⊔ pg [x]) ab x
          omega
        | cons c l =>
          exfalso
          rw [List.getLast?_cons_cons] at hx
          exact (List.nodup_cons.1 nd'.2).1 (mem_last hx)
      · have xa : x ≠ a := by
          rintro rfl
          exact nd'.1 (mem_last hx)
        rw [d_sup_of_ne _ ab xa xb]
        exact h4 x hx

theorem to_graph (M : Multiset (List V)) : (∀ l ∈ M, Pth G l) → (vs M).Nodup →
    ∃ F ≤ G, IsLinearForest F ∧ (∀ v ∉ vs M, d F v = 0) ∧ ∀ l ∈ M,
      (∀ x ∈ l.head?, d F x ≤ 1) ∧ (∀ x ∈ l.getLast?, d F x ≤ 1) ∧
      ∀ s t u w, l = s ++ u :: w :: t → F.Adj u w := by
  induction M using Multiset.induction_on with
  | empty =>
    intro _ _
    have hb : IsLinearForest (⊥ : SimpleGraph V) := isLinearForest_bot
    refine ⟨⊥, bot_le, hb, fun v _ => ?_, fun l hl => absurd hl (Multiset.notMem_zero l)⟩
    by_contra k
    obtain ⟨y, hy⟩ := exists_adj (Nat.one_le_iff_ne_zero.2 k)
    exact hy
  | cons a M ih =>
    intro hp nd
    rw [vs_cons, Multiset.nodup_add] at nd
    obtain ⟨F, h1, h2, h3, h4⟩ := ih (fun l hl => hp l (Multiset.mem_cons_of_mem hl)) nd.2.1
    have na : a.Nodup := Multiset.coe_nodup.1 nd.1
    have pa := hp a (Multiset.mem_cons_self _ _)
    obtain ⟨k1, k2, k3, k4⟩ := add_path h2 a na fun v hv =>
      h3 v fun m => Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 hv) m
    refine ⟨F ⊔ pg a, sup_le h1 (pg_le a pa.2), k1, fun v hv => ?_, fun l hl => ?_⟩
    · rw [vs_cons, Multiset.mem_add, not_or] at hv
      rw [k2 v fun m => hv.1 (Multiset.mem_coe.2 m)]
      exact h3 v hv.2
    · rcases Multiset.mem_cons.1 hl with rfl | hl
      · refine ⟨k3, k4, fun s t u w e => Or.inr ?_⟩
        subst e
        exact pg_adj s na
      · obtain ⟨m1, m2, m3⟩ := h4 l hl
        have off : ∀ x ∈ l, x ∉ a := by
          intro x hx k
          refine Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 k) ?_
          obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
          rw [vs_cons]
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 hx))
        refine ⟨fun x hx => ?_, fun x hx => ?_, fun s t u w e => Or.inl (m3 s t u w e)⟩
        · rw [k2 x (off x (mem_head hx))]; exact m1 x hx
        · rw [k2 x (off x (mem_last hx))]; exact m2 x hx

/-- Ends of different paths of an optimal cover are not adjacent. -/
theorem Opt.ends_apart {M : Multiset (List V)} {a b : List V} (h : Opt G (a ::ₘ b ::ₘ M))
    {u v : V} (hu : u ∈ a.head? ∨ u ∈ a.getLast?) (hv : v ∈ b.head? ∨ v ∈ b.getLast?) :
    ¬ G.Adj u v := by
  intro uv
  have pa := h.1.1 _ (Multiset.mem_cons_self _ _)
  have pb := h.1.1 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  obtain ⟨a', pa', ea, ua⟩ : ∃ a', Pth G a' ∧ (a' : Multiset V) = a ∧ u ∈ a'.getLast? := by
    rcases hu with hu | hu
    · exact ⟨a.reverse, pa.rev, Multiset.coe_reverse a, by rwa [List.getLast?_reverse]⟩
    · exact ⟨a, pa, rfl, hu⟩
  obtain ⟨b', pb', eb, vb⟩ : ∃ b', Pth G b' ∧ (b' : Multiset V) = b ∧ v ∈ b'.head? := by
    rcases hv with hv | hv
    · exact ⟨b, pb, rfl, hv⟩
    · exact ⟨b.reverse, pb.rev, Multiset.coe_reverse b, by rwa [List.head?_reverse]⟩
  refine h.no_merge (a' := a' ++ b') ⟨by simp [pa'.1], List.isChain_append.2
    ⟨pa'.2, pb'.2, fun x hx y hy => ?_⟩⟩ (by rw [← Multiset.coe_add, ea, eb])
  rw [Option.mem_def] at hx hy ua vb
  obtain rfl := Option.some_inj.1 (ua.symm.trans hx)
  obtain rfl := Option.some_inj.1 (vb.symm.trans hy)
  exact uv

end Lists

/- Five-regular graphs -/

theorem five_regular (G : SimpleGraph V) (five : ∀ v, d G v = 5) :
    HasLinearForestDecomposition G 3 := by
  classical
  obtain ⟨M, hM⟩ := exists_opt G
  have ndM : (vs M).Nodup := hM.1.2 ▸ Finset.univ.nodup
  obtain ⟨F, FG, lF, -, hF⟩ := to_graph M hM.1.1 ndM
  -- paths through a vertex
  have same : ∀ l ∈ M, ∀ l' ∈ M, ∀ v, v ∈ l → v ∈ l' → l = l' := by
    intro l hl l' hl' v h1 h2
    by_contra ne
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    rcases Multiset.mem_cons.1 hl' with e | hl'
    · exact ne e.symm
    · exact hM.1.nodup.2 l' hl' v h1 h2
  have closed : ∀ l ∈ M, Bad G l → ∀ x ∈ l, ∀ y, G.Adj x y → y ∈ l := by
    intro l hl hb
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    exact hM.closed five hb
  have nod : ∀ l ∈ M, l.Nodup := by
    intro l hl
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    exact hM.1.nodup.1
  have long : ∀ l ∈ M, 2 ≤ l.length := by
    intro l hl
    have := List.length_pos_iff.2 (hM.1.1 l hl).1
    by_contra k
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by omega)
    obtain ⟨y, hy⟩ := exists_adj (show 1 ≤ d G v by rw [five]; omega)
    have := closed _ hl (Or.inl rfl) v (by simp) y hy
    simp at this
    exact hy.ne this.symm
  -- neighbours along the path
  have nbr : ∀ l ∈ M, ∀ s r v, l = s ++ v :: r →
      (r ≠ [] → ∃ w ∈ r, F.Adj v w) ∧ (s ≠ [] → ∃ w ∈ s, F.Adj v w) := by
    intro l hl s r v e
    have adj := (hF l hl).2.2
    constructor
    · intro hr
      obtain ⟨w, t, rfl⟩ := List.exists_cons_of_ne_nil hr
      exact ⟨w, by simp, adj s t v w e⟩
    · intro hs
      obtain ⟨w, hw⟩ := exists_last hs
      have e' : s = s.dropLast ++ [w] := (List.dropLast_append_getLast? w hw).symm
      refine ⟨w, mem_last hw, (adj s.dropLast r w v ?_).symm⟩
      have k : s.dropLast ++ w :: v :: r = (s.dropLast ++ [w]) ++ v :: r := by simp
      rw [k, ← e', e]
  have pos : ∀ v, 1 ≤ d F v := by
    intro v
    obtain ⟨l, hl, hv⟩ := hM.1.mem v
    obtain ⟨s, r, e⟩ := List.append_of_mem hv
    have k := nbr l hl s r v e
    by_cases hr : r = []
    · by_cases hs : s = []
      · have := long l hl
        rw [e, hr, hs] at this
        simp at this
      · obtain ⟨w, -, a⟩ := k.2 hs
        exact d_pos a
    · obtain ⟨w, -, a⟩ := k.1 hr
      exact d_pos a
  have isEnd : ∀ l ∈ M, ∀ v ∈ l, d F v = 1 → v ∈ l.head? ∨ v ∈ l.getLast? := by
    intro l hl v hv h1
    obtain ⟨s, r, e⟩ := List.append_of_mem hv
    have k := nbr l hl s r v e
    by_cases hr : r = []
    · right
      rw [e, hr]; simp
    by_cases hs : s = []
    · left
      rw [e, hs]; simp
    exfalso
    obtain ⟨w, hw, a⟩ := k.1 hr
    obtain ⟨w', hw', a'⟩ := k.2 hs
    have nd := nod l hl
    rw [e, List.nodup_append] at nd
    have : w ≠ w' := fun q => nd.2.2 w' hw' w (List.mem_cons_of_mem _ hw) q.symm
    have := two_le_d this a a'
    omega
  have two : ∀ v, d F v ≤ 2 := lF.2
  let H := G \ F
  have par : Par G F H := ⟨fun x y a b => b.2 a, fun x y => by
    have := @FG x y
    change G.Adj x y ↔ F.Adj x y ∨ (G.Adj x y ∧ ¬ F.Adj x y)
    tauto⟩
  have deg : ∀ v, d F v + d H v = 5 := fun v => (par.d_add v).trans (five v)
  -- adjacent vertices of degree four are the two ends of a bad path
  have pair : ∀ u v, H.Adj u v → d H u = 4 → d H v = 4 → ∃ l ∈ M, Bad G l ∧ 3 ≤ l.length ∧
      ((u ∈ l.head? ∧ v ∈ l.getLast?) ∨ (v ∈ l.head? ∧ u ∈ l.getLast?)) := by
    intro u v uv hu hv
    have du := deg u
    have dv := deg v
    obtain ⟨l, hl, ul⟩ := hM.1.mem u
    obtain ⟨l', hl', vl⟩ := hM.1.mem v
    have eu := isEnd l hl u ul (by omega)
    have ev := isEnd l' hl' v vl (by omega)
    have e : l = l' := by
      by_contra ne
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
      rcases Multiset.mem_cons.1 hl' with e | hl''
      · exact ne e.symm
      obtain ⟨M'', rfl⟩ := Multiset.exists_cons_of_mem hl''
      exact hM.ends_apart eu ev uv.1
    subst e
    have ends : (u ∈ l.head? ∧ v ∈ l.getLast?) ∨ (v ∈ l.head? ∧ u ∈ l.getLast?) := by
      rcases eu with eu | eu <;> rcases ev with ev | ev
      · rw [Option.mem_def] at eu ev
        exact absurd (Option.some_inj.1 (eu.symm.trans ev)) uv.1.ne
      · exact Or.inl ⟨eu, ev⟩
      · exact Or.inr ⟨ev, eu⟩
      · rw [Option.mem_def] at eu ev
        exact absurd (Option.some_inj.1 (eu.symm.trans ev)) uv.1.ne
    have three : 3 ≤ l.length := by
      by_contra k
      have := long l hl
      obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show l.length = 2 by omega)
      have ab := (hF l hl).2.2 [] [] a b (by rw [e]; rfl)
      rw [e] at ends
      simp at ends
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact uv.2 ab
      · exact uv.2 ab.symm
    refine ⟨l, hl, Or.inr ⟨three, fun x hx y hy => ?_⟩, three, ends⟩
    rw [Option.mem_def] at hx hy
    rcases ends with ⟨p, q⟩ | ⟨p, q⟩
    · obtain rfl := Option.some_inj.1 (hx.symm.trans p)
      obtain rfl := Option.some_inj.1 (hy.symm.trans q)
      exact uv.1
    · obtain rfl := Option.some_inj.1 (hx.symm.trans p)
      obtain rfl := Option.some_inj.1 (hy.symm.trans q)
      exact uv.1.symm
  -- one star at the first vertex of each bad path
  let S : V → Prop := fun s => ∃ l ∈ M, Bad G l ∧ s ∈ l.head?
  let W : V → V → Prop := fun x s => S s ∧ H.Adj x s ∧ d H x = 3
  have uni : ∀ x s s', W x s → W x s' → s = s' := by
    rintro x s s' ⟨⟨l, hl, bl, h1⟩, a, -⟩ ⟨⟨l', hl', bl', h1'⟩, a', -⟩
    have x1 := closed l hl bl s (mem_head h1) x a.1.symm
    have x2 := closed l' hl' bl' s' (mem_head h1') x a'.1.symm
    obtain rfl := same l hl l' hl' x x1 x2
    rw [Option.mem_def] at h1 h1'
    exact Option.some_inj.1 (h1.symm.trans h1')
  let f : V → Option V := fun x => if h : ∃ s, W x s then some h.choose else none
  have hf : ∀ x s, f x = some s ↔ W x s := by
    intro x s
    by_cases h : ∃ s, W x s
    · have e : f x = some h.choose := dif_pos h
      rw [e, Option.some_inj]
      exact ⟨fun k => k ▸ h.choose_spec, fun k => uni x _ _ h.choose_spec k⟩
    · have e : f x = none := dif_neg h
      rw [e]
      exact ⟨fun k => by simp at k, fun k => absurd ⟨s, k⟩ h⟩
  have dS : ∀ s, S s → d H s = 4 := by
    rintro s ⟨l, hl, -, h1⟩
    have := (hF l hl).1 s h1
    have := pos s
    have := deg s
    omega
  have fibre : ∀ s, S s → {x | f x = some s}.ncard = 3 := by
    intro s hs
    have h4 := dS s hs
    obtain ⟨l, hl, bl, h1⟩ := hs
    have h3 : 3 ≤ l.length := by
      rcases bl with k | k
      · have := long l hl
        omega
      · exact k.1
    have cl : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, G.Adj x y := by
      rcases bl with k | k
      · omega
      · exact k.2
    obtain ⟨t, ht⟩ := exists_last (hM.1.1 l hl).1
    have st : H.Adj s t := by
      refine ⟨cl s h1 t ht, fun k => ?_⟩
      obtain ⟨a, b, r, e⟩ : ∃ a b r, l = a :: b :: r := by
        match l, h3 with
        | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
      have hr : r ≠ [] := by
        rintro rfl
        rw [e] at h3
        simp at h3
      have ab := (hF l hl).2.2 [] r a b (by rw [e]; rfl)
      rw [e] at h1 ht
      simp at h1
      subst h1
      have d1 := (hF l hl).1 a (by rw [e]; simp)
      obtain rfl := eq_of_d_le_one d1 ab k
      rw [List.getLast?_cons_cons, last_cons hr] at ht
      have nd := nod l hl
      rw [e] at nd
      exact (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1 (mem_last ht)
    have dt : d H t = 4 := by
      have := (hF l hl).2.1 t ht
      have := pos t
      have := deg t
      omega
    have e : {x | f x = some s} = H.neighborSet s \ {t} := by
      ext x
      change f x = some s ↔ H.Adj s x ∧ ¬ x = t
      rw [hf]
      constructor
      · rintro ⟨-, a, h⟩
        refine ⟨a.symm, ?_⟩
        rintro rfl
        omega
      · rintro ⟨a, ne⟩
        refine ⟨⟨l, hl, bl, h1⟩, a.symm, ?_⟩
        by_contra k
        have : d H x = 4 := by
          have := two x
          have := pos x
          have := deg x
          omega
        obtain ⟨l', hl', -, -, h5⟩ := pair s x a h4 this
        have sl' : s ∈ l' := by
          rcases h5 with h5 | h5
          · exact mem_head h5.1
          · exact mem_last h5.2
        obtain rfl := same l hl l' hl' s (mem_head h1) sl'
        rw [Option.mem_def] at h1 ht
        rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
        · exact ne (Option.some_inj.1 ((Option.mem_def.1 h5).symm.trans ht))
        · exact a.ne (Option.some_inj.1 (h1.symm.trans (Option.mem_def.1 h5)))
    have := Set.ncard_sdiff_singleton_add_one (show t ∈ H.neighborSet s from st) (Set.toFinite _)
    rw [← e] at this
    unfold d at h4
    omega
  obtain ⟨A, B, D⟩ := independent_two H (fun v => by
    have := two v
    have := pos v
    have := deg v
    omega) f ⟨fun x s h => by
      have k := (hf x s).1 h
      exact ⟨k.2.2, dS s k.1, k.2.1⟩, fun x s h => fibre s ((hf x s).1 h).1⟩ (by
    intro u v uv hu hv
    obtain ⟨l, hl, bl, -, h⟩ := pair u v uv hu hv
    have ne : ∀ s, S s → ∃ x, f x = some s := by
      intro s hs
      have := fibre s hs
      obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < {x | f x = some s}.ncard by omega)
      exact ⟨x, hx⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl (ne u ⟨l, hl, bl, h⟩)
    · exact Or.inr (ne v ⟨l, hl, bl, h⟩))
  refine ⟨![F, A, B], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨lF, FG⟩
    · exact ⟨D.1, fun x y h => ((D.2.2.2 x y).2 (Or.inl h)).1⟩
    · exact ⟨D.2.1, fun x y h => ((D.2.2.2 x y).2 (Or.inr h)).1⟩
  · intro x y
    have p1 := par.1 x y
    have p2 := D.2.2.1 x y
    have p3 := D.2.2.2 x y
    rw [par.2 x y, p3]
    rw [p3] at p1
    constructor
    · rintro (h | h | h)
      · have n1 : ¬ A.Adj x y := by tauto
        have n2 : ¬ B.Adj x y := by tauto
        refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi n1
        · exact absurd hi n2
      · have n1 : ¬ F.Adj x y := by tauto
        have n2 : ¬ B.Adj x y := by tauto
        refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · rfl
        · exact absurd hi n2
      · have n1 : ¬ F.Adj x y := by tauto
        have n2 : ¬ A.Adj x y := by tauto
        refine ⟨2, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi n1
        · exact absurd hi n2
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V]

/-- One vertex of degree six and all other vertices of degree five. -/
def Near (G : SimpleGraph V) (z : V) : Prop :=
  d G z = 6 ∧ ∀ v, v ≠ z → d G v = 5

/-- Every edge joining two vertices of degree four is incident to `h`. -/
def Hub (G : SimpleGraph V) (h : V) : Prop :=
  ∀ u v, G.Adj u v → d G u = 4 → d G v = 4 → u = h ∨ v = h

def Almost (G : SimpleGraph V) : Prop :=
  (∀ v, d G v = 5 ∨ d G v = 6) ∧ ∀ x y, G.Reachable x y → d G x = 6 → d G y = 6 → x = y

variable {G : SimpleGraph V} {M : Multiset (List V)} {A : List V} {z : V}

noncomputable def innerD (G : SimpleGraph V) (A : List V) (x : V) :=
  {v | G.Adj x v ∧ v ∈ A}.ncard

theorem inner_eq {x : V} (full : ∀ y, G.Adj x y → y ∈ A) : innerD G A x = d G x := by
  exact congrArg Set.ncard (Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h,full y h⟩⟩)

theorem Opt.inner_last {M : Multiset (List V)} {A : List V} {x y : V} (h : Opt G (A ::ₘ M))
    (hb : Bad G A) (hx : x ∈ A.head?) (hy : y ∈ A.getLast?) :
    innerD G A x ≤ innerD G A y := by
  classical
  have e : ∀ u, innerD G A u = ((G.neighborFinset u).filter (· ∈ A)).card := fun u => by
    unfold innerD
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp
  rw [e,e]
  have nd := h.1.nodup.1
  have pA := h.1.1 _ (Multiset.mem_cons_self _ _)
  refine Finset.card_le_card_of_forall_subsingleton
      (fun z w => ∃ s t, A = s ++ w :: z :: t) ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, G.mem_neighborFinset] at hz
    obtain ⟨hz,zA⟩ := hz
    obtain ⟨s, t, rfl⟩ := List.append_of_mem zA
    have hs : s ≠ [] := by
      rintro rfl
      simp at hx
      exact hz.ne hx.symm
    obtain ⟨w, hw⟩ := exists_last hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' ++ [w] :=
      ⟨s.dropLast, (List.dropLast_append_getLast? w hw).symm⟩
    refine ⟨w, ?_, s', t, by simp⟩
    rw [Finset.mem_filter, G.mem_neighborFinset]
    refine ⟨?_, by simp⟩
    have c := List.isChain_append.1 pA.2
    -- reverse the part before `z`
    have p : Pth G ((s' ++ [w]).reverse ++ z :: t) := by
      refine ⟨by simp, List.isChain_append.2 ⟨(Pth.rev ⟨hs, c.1⟩).2, c.2.1, fun u hu v hv => ?_⟩⟩
      rw [List.getLast?_reverse] at hu
      rw [List.head?_append, Option.mem_def.1 hu] at hx
      simp at hx hv
      subst hx hv
      exact hz
    have k := h.one p (by rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_reverse])
    rcases bad_of_bd (l := (s' ++ [w]).reverse ++ z :: t) (by rw [← bd_bad hb]; exact k.1) with b | ⟨_, b⟩
    · simp at b
    · refine (b w ?_ y ?_).symm
      · rwa [head_rev_append hs]
      · rwa [last_append (by simp), ← last_append (l := s' ++ [w]) (by simp)]
  · rintro w - z ⟨-, s, t, e⟩ z' ⟨-, s', t', e'⟩
    have n := nd
    rw [e] at n
    have := next_unique _ _ n (e.symm.trans e')
    exact (List.cons.inj this).1

theorem Opt.inner_le (h : Opt G (A ::ₘ M)) (hb : Bad G A) {x : V} (hx : x ∈ A) :
    ∀ y ∈ A, innerD G A x ≤ innerD G A y := by
  let P := fun v => innerD G A x ≤ innerD G A v
  have back : ∀ (s t : List V) (z : V), A = s ++ z :: t → P z →
      ∀ y ∈ s, P y := by
    intro s
    induction s using List.reverseRecOn with
    | nil => intro t z _ _ y hy; simp at hy
    | append_singleton s w ih =>
      intro t z e fz
      have fw : P w := by
        have h' := h
        have hb' := hb
        rw [e] at h' hb'
        obtain ⟨b, o⟩ := h'.rotate hb'
        have same : ∀ v, v ∈ z :: t ++ (s ++ [w]) ↔ v ∈ A := fun v => by
          rw [e]; simp only [List.mem_append, List.mem_cons]; tauto

        have step := o.inner_last b (x := z) (y := w) (by simp) (by
          rw [last_append (by simp), last_append (by simp)]; simp)
        have e' : ∀ v, innerD G (z :: t ++ (s ++ [w])) v = innerD G A v := fun v =>
          congrArg Set.ncard (Set.ext fun u => and_congr_right fun _ => same u)
        rw [e',e'] at step
        exact le_trans fz step
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ih (z :: t) w (by rw [e]; simp) fw y hy
      · simp at hy
        exact hy ▸ fw
  obtain ⟨s, t, e⟩ := List.append_of_mem hx
  -- the first vertex, then the last, then all
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil (h.1.1 _ (Multiset.mem_cons_self _ _)).1
  have fa : P a := by
    cases s with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact le_rfl
    | cons b s =>
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact back _ t x e le_rfl a (by simp)
  obtain ⟨l, hl⟩ := exists_last (l := a :: A') (by simp)
  have fl : P l := le_trans fa (h.inner_last hb (x := a) (by simp) hl)
  have el : a :: A' = (a :: A').dropLast ++ [l] := (List.dropLast_append_getLast? l hl).symm
  intro y hy
  rw [el] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact back _ [] l el fl y hy
  · simp at hy
    exact hy ▸ fl

/-- On a bad path of an optimal cover, every vertex has the same number of neighbours on the
path. -/
theorem inside (o : Opt G (A ::ₘ M)) (b : Bad G A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    innerD G A x = innerD G A y := le_antisymm (o.inner_le b hx y hy) (o.inner_le b hy x hx)

theorem expandPieces {C : Finset V} {Bs : Finset (Finset V)} {T : Multiset (List V)}
    (h : St G C Bs T) : ∃ C Bs T, St G C Bs T ∧
      ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y := by
  suffices aux : ∀ n (C : Finset V) (Bs : Finset (Finset V)) (T : Multiset (List V)),
      T.card = n → St G C Bs T → ∃ C Bs T, St G C Bs T ∧
        ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y from aux _ C Bs T rfl h
  intro n
  induction n with
  | zero =>
    intro C Bs T hT h
    obtain rfl := Multiset.card_eq_zero.1 hT
    exact ⟨C,Bs,0,h,fun _ _ _ _ P hP => absurd hP (Multiset.notMem_zero P)⟩
  | succ n ih =>
    intro C Bs T hT h
    by_cases k : ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y
    · exact ⟨C,Bs,T,h,k⟩
    push Not at k
    obtain ⟨B,hB,x,hx,P,hP,y,hy,xy⟩ := k
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hP
    obtain ⟨C', Bs', h'⟩ := h.step hB hx hy xy
    exact ih C' Bs' T' (by simpa using hT) h'

theorem pieces (o : Opt G (A ::ₘ M)) (b : Bad G A) {x y : V} (hx : x ∈ A) (xy : G.Adj x y)
    (hy : y ∉ A) : ∃ C Bs T, St G C Bs T ∧
      ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y := by
  classical
  refine expandPieces (C := ∅) (Bs := {A.toFinset}) (T := M) (G := G) ⟨?_, ?_, by simp⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.1 hB
    exact ⟨A, 0, rfl, b, by simpa using o, fun P hP => absurd hP (Multiset.notMem_zero P),
      fun D hD ne => absurd (Finset.mem_singleton.1 hD) ne⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.1 hB
    exact ⟨x, List.mem_toFinset.2 hx, y, fun m => hy (List.mem_toFinset.1 m), xy⟩

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {z : V}

theorem Near.bounds (n : Near G z) (v : V) : 5 ≤ d G v ∧ d G v ≤ 6 := by
  by_cases e : v = z
  · rw [e,n.1]; omega
  · rw [n.2 v e]; omega

theorem St.impossible {C : Finset V} {Bs : Finset (Finset V)} {T : Multiset (List V)}
    (n : Near G z) (h : St G C Bs T)
    (no : ∀ B ∈ Bs, ∀ x ∈ B, ∀ P ∈ T, ∀ y ∈ P, ¬ G.Adj x y) : False := by
  classical
  have cN : ∀ v, (G.neighborFinset v).card = d G v := fun v => by
    unfold d
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
  let cost := fun x => (C.bipartiteAbove G.Adj x).card
  have three : ∀ B ∈ Bs, 3 ≤ ∑ x ∈ B, (cost x + if x = z then 2 else 0) := by
    intro B hB
    obtain ⟨A, J, eA, bA, oA, -, -⟩ := h.wit B hB
    have nd := oA.1.nodup.1
    obtain ⟨x₀, hx₀, y₀, hy₀, a₀⟩ := h.out B hB
    rw [Finset.sum_add_distrib]
    by_cases bz : z ∈ B
    · obtain ⟨c,hc,k,-⟩ := h.to_centre no hB hx₀ hy₀ a₀
      have one : 1 ≤ cost x₀ := Finset.card_pos.2 ⟨c,(Finset.mem_bipartiteAbove _).2 ⟨hc,k⟩⟩
      have one' := one.trans (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hx₀)
      simp [bz]
      omega
    simp only [Finset.sum_ite_eq', if_neg bz, add_zero]
    unfold cost
    have out : ∀ x ∈ B, ∃ y ∉ B, G.Adj x y := by
      intro x hx
      by_contra k
      push Not at k
      have mA : ∀ v, v ∈ A ↔ v ∈ B := fun v => by rw [← eA, List.mem_toFinset]
      have eq := inside oA bA ((mA x).2 hx) ((mA x₀).2 hx₀)
      have full : ∀ v, G.Adj x v → v ∈ A :=
        fun v hv => (mA v).2 (by_contra fun nn => k v nn hv)
      have lt : innerD G A x₀ < d G x₀ :=
        Set.ncard_lt_ncard ⟨fun _ h => h.1, fun sub => hy₀ ((mA y₀).1 (sub a₀).2)⟩ (Set.toFinite _)
      rw [inner_eq full,n.2 x (fun e => bz (e ▸ hx))] at eq
      rw [n.2 x₀ (fun e => bz (e ▸ hx₀))] at lt
      omega
    rcases bA with one | ⟨len, -⟩
    · have c1 : B.card = 1 := by rw [← eA, List.toFinset_card_of_nodup nd, one]
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 c1
      rw [Finset.sum_singleton]
      have : G.neighborFinset x ⊆ C.bipartiteAbove G.Adj x := by
        intro y hy
        rw [G.mem_neighborFinset] at hy
        obtain ⟨c, hc, -, k⟩ := h.to_centre no hB (Finset.mem_singleton_self x)
          (fun k => hy.ne (Finset.mem_singleton.1 k).symm) hy
        rcases k with rfl | k
        · exact (Finset.mem_bipartiteAbove _).2 ⟨hc, hy⟩
        · rw [c1] at k
          omega
      have := Finset.card_le_card this
      rw [cN] at this
      have := n.bounds x
      omega
    · have c3 : 3 ≤ B.card := by rw [← eA, List.toFinset_card_of_nodup nd]; exact len
      calc 3 ≤ B.card := c3
        _ = ∑ _x ∈ B, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          obtain ⟨y, hy, a⟩ := out x hx
          obtain ⟨c, hc, k, -⟩ := h.to_centre no hB hx hy a
          exact Finset.card_pos.2 ⟨c, (Finset.mem_bipartiteAbove _).2 ⟨hc, k⟩⟩
  have dis : (Bs : Set (Finset V)).PairwiseDisjoint id := by
    intro B hB D hD ne
    refine Finset.disjoint_left.2 fun v (hv : v ∈ B) (hv' : v ∈ D) => ?_
    obtain ⟨A, J, eA, -, oA, -, aD⟩ := h.wit B hB
    obtain ⟨P, hP, a⟩ := aD D hD ne.symm
    rw [← eA, List.mem_toFinset] at hv
    exact oA.1.nodup.2 P (Multiset.mem_add.2 (Or.inl hP)) v hv (a.sub v hv')
  have lower : 3 * Bs.card ≤ ∑ x ∈ Bs.biUnion id, (cost x + if x = z then 2 else 0) := by
    rw [Finset.sum_biUnion dis, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum three
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at lower
  unfold cost at lower
  have upper : ∑ x ∈ Bs.biUnion id, (C.bipartiteAbove G.Adj x).card ≤ 6 * C.card := by
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans ?_ (n.bounds c).2
    rw [← cN c]
    refine Finset.card_le_card fun x hx => ?_
    rw [G.mem_neighborFinset]
    exact ((Finset.mem_bipartiteBelow _).1 hx).2.symm
  have := h.cnt
  split at lower <;> omega

/-- In a connected graph satisfying `Near G z`, no path of an optimal cover is bad. -/
theorem all_good {M : Multiset (List V)} {A : List V}
    (co : G.Connected) (n : Near G z) (o : Opt G (A ::ₘ M)) : ¬ Bad G A := by
  intro b
  have cl : ∀ x y, G.Adj x y → x ∈ A → y ∈ A := by
    intro x y xy hx
    by_contra hy
    obtain ⟨C,Bs,T,h,no⟩ := pieces o b hx xy hy
    exact h.impossible n no
  obtain ⟨x,l,e⟩ := List.exists_cons_of_ne_nil (o.1.1 _ (Multiset.mem_cons_self _ _)).1
  have all : ∀ y, y ∈ A := fun y => reach_closed (· ∈ A) cl (co x y) (by simp [e])
  obtain ⟨y,a⟩ := exists_adj (show 1 ≤ d G z by rw [n.1]; decide)
  have eq := inside o b (all z) (all y)
  rw [inner_eq (fun u _ => all u), inner_eq (fun u _ => all u), n.1,n.2 y a.ne.symm] at eq
  omega

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G F : SimpleGraph V} {z : V}

structure Initial (G F : SimpleGraph V) : Prop where
  sub : F ≤ G
  lf : IsLinearForest F
  pos : ∀ v, 1 ≤ d F v
  keep : ∀ u v, G.Adj u v → d F u = 1 → d F v = 1 → F.Adj u v

theorem initial (co : G.Connected) (n : Near G z) : ∃ F, Initial G F := by
  classical
  obtain ⟨M, hM⟩ := exists_opt G
  have ndM : (vs M).Nodup := hM.1.2 ▸ Finset.univ.nodup
  obtain ⟨F, FG, lF, -, hF⟩ := to_graph M hM.1.1 ndM
  have good : ∀ l ∈ M, ¬ Bad G l := by
    intro l hl
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    exact all_good co n hM
  have nod : ∀ l ∈ M, l.Nodup := by
    intro l hl
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
    exact hM.1.nodup.1
  have long : ∀ l ∈ M, 2 ≤ l.length := by
    intro l hl
    have := List.length_pos_iff.2 (hM.1.1 l hl).1
    by_contra k
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (show l.length = 1 by omega)
    exact good _ hl (Or.inl rfl)
  -- neighbours along the path
  have nbr : ∀ l ∈ M, ∀ s r v, l = s ++ v :: r →
      (r ≠ [] → ∃ w ∈ r, F.Adj v w) ∧ (s ≠ [] → ∃ w ∈ s, F.Adj v w) := by
    intro l hl s r v e
    have adj := (hF l hl).2.2
    constructor
    · intro hr
      obtain ⟨w, t, rfl⟩ := List.exists_cons_of_ne_nil hr
      exact ⟨w, by simp, adj s t v w e⟩
    · intro hs
      obtain ⟨w, hw⟩ := exists_last hs
      have e' : s = s.dropLast ++ [w] := (List.dropLast_append_getLast? w hw).symm
      refine ⟨w, mem_last hw, (adj s.dropLast r w v ?_).symm⟩
      have k : s.dropLast ++ w :: v :: r = (s.dropLast ++ [w]) ++ v :: r := by simp
      rw [k, ← e', e]
  have pos : ∀ v, 1 ≤ d F v := by
    intro v
    obtain ⟨l, hl, hv⟩ := hM.1.mem v
    obtain ⟨s, r, e⟩ := List.append_of_mem hv
    have k := nbr l hl s r v e
    by_cases hr : r = []
    · by_cases hs : s = []
      · have := long l hl
        rw [e, hr, hs] at this
        simp at this
      · obtain ⟨w, -, a⟩ := k.2 hs
        exact d_pos a
    · obtain ⟨w, -, a⟩ := k.1 hr
      exact d_pos a
  have isEnd : ∀ l ∈ M, ∀ v ∈ l, d F v = 1 → v ∈ l.head? ∨ v ∈ l.getLast? := by
    intro l hl v hv h1
    obtain ⟨s, r, e⟩ := List.append_of_mem hv
    have k := nbr l hl s r v e
    by_cases hr : r = []
    · right
      rw [e, hr]; simp
    by_cases hs : s = []
    · left
      rw [e, hs]; simp
    exfalso
    obtain ⟨w, hw, a⟩ := k.1 hr
    obtain ⟨w', hw', a'⟩ := k.2 hs
    have nd := nod l hl
    rw [e, List.nodup_append] at nd
    have : w ≠ w' := fun q => nd.2.2 w' hw' w (List.mem_cons_of_mem _ hw) q.symm
    have := two_le_d this a a'
    omega
  refine ⟨F,FG,lF,pos,?_⟩
  intro u v a du dv
  by_contra k
  have uv : (G \ F).Adj u v := ⟨a,k⟩
  · obtain ⟨l, hl, ul⟩ := hM.1.mem u
    obtain ⟨l', hl', vl⟩ := hM.1.mem v
    have eu := isEnd l hl u ul (by omega)
    have ev := isEnd l' hl' v vl (by omega)
    have e : l = l' := by
      by_contra ne
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hl
      rcases Multiset.mem_cons.1 hl' with e | hl''
      · exact ne e.symm
      obtain ⟨M'', rfl⟩ := Multiset.exists_cons_of_mem hl''
      exact hM.ends_apart eu ev uv.1
    subst e
    have ends : (u ∈ l.head? ∧ v ∈ l.getLast?) ∨ (v ∈ l.head? ∧ u ∈ l.getLast?) := by
      rcases eu with eu | eu <;> rcases ev with ev | ev
      · rw [Option.mem_def] at eu ev
        exact absurd (Option.some_inj.1 (eu.symm.trans ev)) uv.1.ne
      · exact Or.inl ⟨eu, ev⟩
      · exact Or.inr ⟨ev, eu⟩
      · rw [Option.mem_def] at eu ev
        exact absurd (Option.some_inj.1 (eu.symm.trans ev)) uv.1.ne
    have three : 3 ≤ l.length := by
      by_contra short
      have := long l hl
      obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show l.length = 2 by omega)
      have ab := (hF l hl).2.2 [] [] a b (by rw [e]; rfl)
      rw [e] at ends
      simp at ends
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact uv.2 ab
      · exact uv.2 ab.symm
    refine good _ hl (Or.inr ⟨three, fun x hx y hy => ?_⟩)
    rw [Option.mem_def] at hx hy
    rcases ends with ⟨p, q⟩ | ⟨p, q⟩
    · obtain rfl := Option.some_inj.1 (hx.symm.trans p)
      obtain rfl := Option.some_inj.1 (hy.symm.trans q)
      exact uv.1
    · obtain rfl := Option.some_inj.1 (hx.symm.trans p)
      obtain rfl := Option.some_inj.1 (hy.symm.trans q)
      exact uv.1.symm

theorem cut_towards (lf : IsLinearForest F) {y : V} (yz : y ≠ z) (miss : ¬ F.Adj y z)
    (r : F.Reachable y z) :
    ∃ w, F.Adj y w ∧ d F w = 2 ∧ ¬ (F \ edge y w).Reachable z y := by
  obtain ⟨p,hp⟩ := r.exists_isPath
  cases p with
  | nil => exact absurd rfl yz
  | @cons _ w _ a q =>
    have trail := ((Walk.isTrail_cons a q).1 hp.isTrail).2
    have rwz := reachable_deleteEdges_iff_exists_walk.2 ⟨q,trail⟩
    have wz : w ≠ z := fun e => miss (e ▸ a)
    have pos := reach_pos wz rwz
    obtain ⟨v,hv⟩ := exists_adj pos
    rw [deleteEdges_adj] at hv
    have vy : v ≠ y := by
      rintro rfl
      exact hv.2 (by rw [Set.mem_singleton_iff,Sym2.eq_swap])
    refine ⟨w,a,le_antisymm (lf.2 w) (two_le_d vy hv.1 a.symm),fun k => ?_⟩
    have br : F.IsBridge s(y,w) := isAcyclic_iff_forall_isBridge.1 lf.1 a
    apply (isBridge_iff.1 br)
    refine (k.symm.mono ?_).trans rwz.symm
    intro x v h
    rw [deleteEdges_adj]
    refine ⟨h.1, fun e => h.2 ?_⟩
    rw [Set.mem_singleton_iff,Sym2.eq_iff] at e
    exact (edge_iff a.ne).2 e

structure Change (G F R : SimpleGraph V) (x y w : V) : Prop where
  sub : R ≤ G
  lf : IsLinearForest R
  gain : d R x = d F x + 1
  loss : d R w + 1 = d F w
  same : ∀ v, v ≠ x → v ≠ w → d R v = d F v
  away : ∀ u v, u ≠ y → v ≠ y → (R.Adj u v ↔ F.Adj u v)

theorem changeEdge (sub : F ≤ G) (lf : IsLinearForest F) {x y w : V}
    (a : G.Adj x y) (b : F.Adj y w) (xw : x ≠ w) (dx : d F x ≤ 1)
    (r : ¬ (F \ edge y w).Reachable x y) : ∃ R, Change G F R x y w := by
  classical
  let K := F \ edge y w
  have kf : K ≤ F := sdiff_le
  have hy := d_sdiff_left b
  have hw := d_sdiff_right b
  have hx := d_sdiff_of_ne F b.ne a.ne xw
  have ly : d K y ≤ 1 := by
    have k : d F y ≤ 2 := lf.2 y
    change d K y + 1 = _ at hy
    omega
  have ll := lf_sup a.ne (lf_anti kf lf) (show d K x ≤ 1 from hx.trans_le dx) ly r
  rw [sup_comm] at ll
  have nd := d_new K a.ne (fun h => r h.reachable)
  refine ⟨edge x y ⊔ K, ?_, ll, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rcases h with h | h
    · rcases (edge_iff a.ne).1 h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact a
      · exact a.symm
    · exact sub (kf h)
  · have e := nd x
    rw [if_pos rfl, if_neg a.ne] at e
    change d K x = _ at hx
    omega
  · have e := nd w
    rw [if_neg xw.symm,if_neg b.ne.symm] at e
    change d K w + 1 = _ at hw
    omega
  · intro v vx vw
    have e := nd v
    rw [if_neg vx] at e
    by_cases vy : v = y
    · subst v
      rw [if_pos rfl] at e
      change d K y + 1 = _ at hy
      omega
    · rw [if_neg vy] at e
      have q : d K v = d F v := d_sdiff_of_ne F b.ne vy vw
      omega
  · intro u v uy vy
    simp only [K,sup_adj,sdiff_adj,edge_iff b.ne,edge_iff a.ne,uy,vy]
    tauto

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G F R : SimpleGraph V} {z x y w : V} {C : Finset V}

structure Shift (G F R : SimpleGraph V) (z x : V) (C : Finset V) : Prop where
  sub : R ≤ G
  lf : IsLinearForest R
  gain : d R z = d F z + 1
  loss : d R x + 1 = d F x
  same : ∀ v, v ≠ z → v ≠ x → d R v = d F v
  keep : ∀ u v, u ∉ C → v ∉ C → F.Adj u v → R.Adj u v

theorem Shift.mono {D : Finset V} (s : Shift G F R z x C) (h : C ⊆ D) : Shift G F R z x D :=
  ⟨s.sub,s.lf,s.gain,s.loss,s.same,fun u v a b => s.keep u v (mt (@h u) a) (mt (@h v) b)⟩

theorem Change.shift (ch : Change G F R z y x) (hy : y ∈ C) : Shift G F R z x C :=
  ⟨ch.sub,ch.lf,ch.gain,ch.loss,ch.same,fun u v a b =>
    (ch.away u v (fun e => a (e.symm ▸ hy)) (fun e => b (e.symm ▸ hy))).2⟩

open Classical in
theorem Shift.next (s : Shift G F R z x C) (dx : d F x = 1)
    (a : G.Adj x y) (b : F.Adj y w) (ny : y ∉ C) (nw : w ∉ C) (zw : z ≠ w) :
    ∃ T, Shift G F T z w (insert y C) := by
  classical
  have zero : d R x = 0 := by have := s.loss; omega
  have bx := s.keep y w ny nw b
  have xw : x ≠ w := by
    rintro rfl
    have := d_pos bx.symm
    omega
  have zx : z ≠ x := by
    rintro rfl
    have := s.gain
    omega
  have r : ¬ (R \ edge y w).Reachable x y := fun h => by
    have := reach_pos a.ne (h.mono (show R \ edge y w ≤ R from sdiff_le))
    omega
  obtain ⟨T,t⟩ := changeEdge s.sub s.lf a bx xw (by omega) r
  refine ⟨T,t.sub,t.lf,?_,?_,?_,?_⟩
  · rw [t.same z zx zw,s.gain]
  · rw [t.loss,s.same w zw.symm xw.symm]
  · intro v vz vw
    by_cases vx : v = x
    · rw [vx,t.gain,zero,dx]
    · rw [t.same v vx vw,s.same v vz vx]
  · intro u v hu hv h
    rw [Finset.mem_insert,not_or] at hu hv
    exact (t.away u v hu.1 hv.1).2 (s.keep u v hu.2 hv.2 h)

def Middle (F : SimpleGraph V) (z y : V) : Prop :=
  d F y = 2 ∧ ¬ F.Adj z y ∧ ∀ x, F.Adj y x → d F x = 1

structure Pool (G F : SimpleGraph V) (z : V) (C : Finset V) : Prop where
  mid : ∀ y ∈ C, Middle F z y
  wit : ∀ y ∈ C, ∀ x, F.Adj y x → ∃ R, Shift G F R z x C

theorem nCardNbr (F : SimpleGraph V) [DecidableRel F.Adj] (v : V) :
    (F.neighborFinset v).card = d F v := by
  unfold d
  rw [Set.ncard_eq_toFinset_card', ← F.neighborFinset_def]

theorem Pool.escape (p : Pool G F z C) (n : Near G z) (size : 2 ≤ C.card) (dz : d F z = 1) :
    ∃ u ∈ C, ∃ x y, F.Adj u x ∧ G.Adj x y ∧ y ∉ C ∧ ¬ F.Adj z y := by
  classical
  let U := C.biUnion (fun u => F.neighborFinset u)
  let D := C ∪ F.neighborFinset z
  have mem : ∀ x ∈ U, ∃ u ∈ C, F.Adj u x := by
    intro x hx
    obtain ⟨u,hu,a⟩ := Finset.mem_biUnion.1 hx
    exact ⟨u,hu,(F.mem_neighborFinset _ _).1 a⟩
  have dis : (C : Set V).PairwiseDisjoint (fun u => F.neighborFinset u) := by
    intro u hu v hv ne
    refine Finset.disjoint_left.2 fun x a b => ?_
    have ux := (F.mem_neighborFinset u x).1 a
    have vx := (F.mem_neighborFinset v x).1 b
    exact ne (eq_of_d_le_one ((p.mid u hu).2.2 x ux).le ux.symm vx.symm)
  have uc : U.card = C.card * 2 := by
    unfold U
    rw [Finset.card_biUnion dis]
    calc
      _ = ∑ _u ∈ C, 2 := Finset.sum_congr rfl fun u hu => (nCardNbr F u).trans (p.mid u hu).1
      _ = _ := by simp
  have dc : D.card ≤ C.card + 1 := by
    have := Finset.card_union_le C (F.neighborFinset z)
    rwa [nCardNbr,dz] at this
  by_contra k
  have five : 5 * U.card ≤ ∑ x ∈ U, (D.bipartiteAbove G.Adj x).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨u,hu,ux⟩ := mem x hx
    refine (n.bounds x).1.trans ?_
    rw [← nCardNbr]
    refine Finset.card_le_card fun y hy => ?_
    rw [G.mem_neighborFinset] at hy
    refine (Finset.mem_bipartiteAbove _).2 ⟨?_,hy⟩
    unfold D
    rw [Finset.mem_union, F.mem_neighborFinset]
    exact or_iff_not_imp_left.2 fun ny => by_contra fun zy => k ⟨u,hu,x,y,ux,hy,ny,zy⟩
  have upper : ∑ x ∈ U, (D.bipartiteAbove G.Adj x).card ≤ 6 * D.card := by
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun y _ => le_trans ?_ (n.bounds y).2
    rw [← nCardNbr]
    exact Finset.card_le_card fun x hx =>
      (G.mem_neighborFinset _ _).2 ((Finset.mem_bipartiteBelow _).1 hx).2.symm
  omega

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G F : SimpleGraph V} {z : V}

def Repair (G F : SimpleGraph V) (z : V) :=
  ∃ w C R, Shift G F R z w C ∧ d F w = 2 ∧ ∀ v ∈ C, d F v = 2

theorem repair (i : Initial G F) (n : Near G z) (dz : d F z = 1) : Repair G F z := by
  classical
  have two : ∀ v, d F v ≤ 2 := i.lf.2
  have ends : ∀ v, d F v ≠ 2 → d F v = 1 := fun v h => by
    have := i.pos v
    have := two v
    omega
  by_contra fail
  let N := G.neighborFinset z \ F.neighborFinset z
  have init : Pool G F z N := by
    have facts : ∀ y ∈ N, G.Adj z y ∧ ¬ F.Adj z y ∧ d F y = 2 ∧ ¬ F.Reachable y z := by
      intro y hy
      simp only [N,Finset.mem_sdiff,mem_neighborFinset] at hy
      obtain ⟨a,b⟩ := hy
      have dy : d F y = 2 := by
        by_contra h
        exact b (i.keep _ _ a dz (ends y h))
      refine ⟨a,b,dy,fun r => ?_⟩
      obtain ⟨w,yw,dw,k⟩ := cut_towards i.lf a.ne.symm (fun h => b h.symm) r
      obtain ⟨R,t⟩ := changeEdge i.sub i.lf a yw (fun e => b (e.symm ▸ yw.symm)) dz.le k
      exact fail ⟨w,{y},R,t.shift (Finset.mem_singleton_self y),dw,fun v hv =>
        (Finset.mem_singleton.1 hv).symm ▸ dy⟩
    have step : ∀ y ∈ N, ∀ x, F.Adj y x → ∃ R, Shift G F R z x N := by
      intro y hy x yx
      obtain ⟨a,b,_,nr⟩ := facts y hy
      obtain ⟨R,t⟩ := changeEdge i.sub i.lf a yx (fun e => b (e.symm ▸ yx.symm)) dz.le
        (fun r => nr (r.symm.mono sdiff_le))
      exact ⟨R,t.shift hy⟩
    refine ⟨?_,step⟩
    intro y hy
    have h := facts y hy
    refine ⟨h.2.2.1,h.2.1,fun x yx => ends x fun dx => ?_⟩
    obtain ⟨R,t⟩ := step y hy x yx
    exact fail ⟨x,N,R,t,dx,fun u hu => (facts u hu).2.2.1⟩
  have size : 2 ≤ N.card := by
    have sub : F.neighborFinset z ⊆ G.neighborFinset z := fun v hv =>
      (G.mem_neighborFinset _ _).2 (i.sub ((F.mem_neighborFinset _ _).1 hv))
    unfold N
    rw [Finset.card_sdiff_of_subset sub,nCardNbr,nCardNbr,n.1,dz]
    decide
  obtain ⟨C,p,mx⟩ := Set.exists_max_image {C | Pool G F z C} Finset.card (Set.toFinite _) ⟨N,init⟩
  change Pool G F z C at p
  obtain ⟨u,hu,x,y,ux,a,ny,zy⟩ := p.escape n (size.trans (mx N init)) dz
  have dx := (p.mid u hu).2.2 x ux
  have xy : ¬ F.Adj x y := fun e => ny ((eq_of_d_le_one dx.le ux.symm e) ▸ hu)
  have dy : d F y = 2 := by
    by_contra h
    exact xy (i.keep _ _ a dx (ends y h))
  obtain ⟨R,s⟩ := p.wit u hu x ux
  have step : ∀ w, F.Adj y w → ∃ T, Shift G F T z w (insert y C) := by
    intro w yw
    have nw : w ∉ C := fun hw => by
      have := (p.mid w hw).2.2 y yw.symm
      omega
    exact s.next dx a yw ny nw (fun e => zy (e.symm ▸ yw.symm))
  have all : ∀ v ∈ insert y C, d F v = 2 := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact dy
    · exact (p.mid v hv).1
  have mid : Middle F z y := by
    refine ⟨dy,zy,fun w yw => ends w fun dw => ?_⟩
    obtain ⟨T,t⟩ := step w yw
    exact fail ⟨w,insert y C,T,t,dw,all⟩
  have ext : Pool G F z (insert y C) := by
    constructor
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact mid
      · exact p.mid v hv
    · intro v hv w vw
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact step w vw
      · obtain ⟨T,t⟩ := p.wit v hv w vw
        exact ⟨T,t.mono (Finset.subset_insert _ _)⟩
  have := mx _ ext
  rw [Finset.card_insert_of_notMem ny] at this
  omega

/-- Remove a linear forest so the remainder has degrees three or four and satisfies `Hub` at
some vertex. -/
theorem internal (co : G.Connected) (n : Near G z) :
    ∃ F H, Par G F H ∧ IsLinearForest F ∧ (∀ v, d H v = 3 ∨ d H v = 4) ∧ ∃ h, Hub H h := by
  obtain ⟨F,i⟩ := initial co n
  have two : ∀ v, d F v ≤ 2 := i.lf.2
  have result : ∃ (R : SimpleGraph V) (h : V), R ≤ G ∧ IsLinearForest R ∧ d R z = 2 ∧
      (∀ x, 1 ≤ d R x) ∧ (∀ x, x ≠ h → (x = z ∨ d R x = 1) → d F x = 1) ∧
      ∀ x y, d F x = 1 → d F y = 1 → F.Adj x y → R.Adj x y := by
    by_cases dz : d F z = 1
    · obtain ⟨w,C,R,s,dw,dc⟩ := repair i n dz
      have nw : ∀ v, d F v = 1 → v ∉ C := fun v e hv => by have := dc v hv; omega
      refine ⟨R,w,s.sub,s.lf,by rw [s.gain,dz],?_,?_,fun x y a b => s.keep x y (nw x a) (nw y b)⟩
      · intro x
        by_cases xz : x = z
        · rw [xz,s.gain]; omega
        by_cases xw : x = w
        · rw [xw]
          have := s.loss
          omega
        rw [s.same x xz xw]
        exact i.pos x
      · intro x xw h
        by_cases xz : x = z
        · exact xz.symm ▸ dz
        rw [← s.same x xz xw]
        exact h.resolve_left xz
    · have dz' := i.pos z
      have := two z
      exact ⟨F,z,i.sub,i.lf,by omega,i.pos,fun _ ne h => h.resolve_left ne,fun _ _ _ _ a => a⟩
  obtain ⟨R,h,rg,l,dz,pos,low,keep⟩ := result
  let H := G \ R
  have par : Par G R H := ⟨fun x y a b => b.2 a,fun x y => by
    have := @rg x y
    change G.Adj x y ↔ R.Adj x y ∨ (G.Adj x y ∧ ¬ R.Adj x y)
    tauto⟩
  have deg : ∀ x, (d H x = 3 ∨ d H x = 4) ∧ (d H x = 4 → x = z ∨ d R x = 1) := by
    intro x
    have add := par.d_add x
    by_cases e : x = z
    · subst x
      rw [n.1,dz] at add
      exact ⟨Or.inr (by omega),fun _ => Or.inl rfl⟩
    rw [n.2 x e] at add
    have := pos x
    have t : d R x ≤ 2 := l.2 x
    exact ⟨by omega,fun _ => Or.inr (by omega)⟩
  refine ⟨R,H,par,l,fun x => (deg x).1,h,?_⟩
  intro u v a du dv
  by_contra e
  obtain ⟨uh,vh⟩ := not_or.1 e
  have eu := low u uh ((deg u).2 du)
  have ev := low v vh ((deg v).2 dv)
  exact a.2 (keep u v eu ev (i.keep u v a.1 eu ev))

end OMA.Ten

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def Big (G : SimpleGraph V) (f : V → V → Prop) (v : V) := d G v = 3 ∧ ∀ s, ¬ f v s
def Free (G : SimpleGraph V) (f : V → V → Prop) (v : V) := d G v = 4 ∧ ∀ x, ¬ f x v
def J (G : SimpleGraph V) (f : V → V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ f u v ∧ ¬ f v u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

structure Plan (G : SimpleGraph V) (h s t : V) (f : V → V → Prop) : Prop where
  deg : ∀ v, d G v = 3 ∨ d G v = 4
  hub : Hub G h
  hf : Free G f h
  hs : G.Adj h s
  ht : G.Adj h t
  ne : s ≠ t
  cen : ∃ x, f x s
  fam : ∀ x u, f x u → d G x = 3 ∧ d G u = 4 ∧ G.Adj x u ∧ {y | f y u}.ncard = 3
  mx : ∀ u, u ≠ h → Free G f u → {x | G.Adj u x ∧ Big G f x}.ncard ≤ 2
  small : (∃ x, f x t) ∨ (∃ u, f t u) ∨ (Free G f t ∧ {x | G.Adj t x ∧ Big G f x}.ncard ≤ 1)
  shared : ∀ x u v, f x u → f x v → u ≠ v →
    ((u = s ∧ v = t) ∨ (u = t ∧ v = s)) ∧ (∀ y, f y s → f y t → y = x) ∧
    ∀ y, G.Adj h y → ∀ w, ¬ f y w

variable {h s t : V} {f : V → V → Prop}

def Family (G : SimpleGraph V) (h : V) (f : V → V → Prop) : Prop :=
  (∀ x, ¬ f x h) ∧ ∀ x u, f x u → d G x = 3 ∧ d G u = 4 ∧ G.Adj x u ∧ {y | f y u}.ncard = 3

def Maxed (G : SimpleGraph V) (h : V) (f : V → V → Prop) : Prop :=
  ∀ u, u ≠ h → Free G f u → {x | G.Adj u x ∧ Big G f x}.ncard ≤ 2

def Sep (f : V → V → Prop) : Prop := ∀ x u v, f x u → f x v → u = v

theorem grow (hf : Family G h f) :
    ∃ g, Family G h g ∧ (∀ x u, f x u → g x u) ∧
      (∀ x u v, g x u → g x v → u ≠ v → f x u ∧ f x v) ∧ Maxed G h g := by
  classical
  let P := fun g => Family G h g ∧ (∀ x u, f x u → g x u) ∧
    (∀ x u v, g x u → g x v → u ≠ v → f x u ∧ f x v)
  obtain ⟨g,p,m⟩ := Set.exists_max_image {g | P g} (fun g => {u | ∃ x, g x u}.ncard)
    (Set.toFinite _) ⟨f,hf,fun _ _ a => a,fun _ _ _ a b _ => ⟨a,b⟩⟩
  obtain ⟨hg,sub,prev⟩ := p
  refine ⟨g,hg,sub,prev,?_⟩
  intro u uh fr
  by_contra k
  obtain ⟨T,st,c⟩ := Set.exists_subset_card_eq
    (show 3 ≤ {x | G.Adj u x ∧ Big G g x}.ncard by omega)
  let r := fun x v => g x v ∨ (x ∈ T ∧ v = u)
  have same : ∀ v, v ≠ u → {y | r y v} = {y | g y v} := fun v ne => by
    ext y
    simp [r,ne]
  have hr : Family G h r := by
    refine ⟨fun x a => a.elim (hg.1 x) (fun b => uh b.2.symm),?_⟩
    rintro x v (a | ⟨hx,rfl⟩)
    · rw [same _ (fun e => fr.2 x (e ▸ a))]
      exact hg.2 x v a
    · have e : {y | r y v} = T := Set.ext fun y =>
        ⟨fun b => b.elim (fun l => absurd l (fr.2 y)) And.left, fun b => Or.inr ⟨b,rfl⟩⟩
      exact ⟨(st hx).2.1,fr.1,(st hx).1.symm,by rw [e,c]⟩
  have pr : P r := by
    refine ⟨hr,fun x v a => Or.inl (sub x v a),?_⟩
    rintro x v w (a | ⟨hx,av⟩) (b | ⟨hx',bw⟩) vw
    · exact prev x v w a b vw
    · exact absurd a ((st hx').2.2 v)
    · exact absurd b ((st hx).2.2 w)
    · exact absurd (av.trans bw.symm) vw
  refine absurd (m r pr) (not_le.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
  constructor
  · rintro v ⟨x,a⟩
    exact ⟨x,Or.inl a⟩
  · intro bad
    obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite T)).1 (by omega)
    obtain ⟨w,hw⟩ := bad (show ∃ w, r w u from ⟨x,Or.inr ⟨hx,rfl⟩⟩)
    exact fr.2 w hw

theorem withLeaf (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G h) (dh : d G h = 4)
    (hs : G.Adj h s) (ht : G.Adj h t) (hf : Family G h f) (sep : Sep f)
    (cs : ∃ x, f x s) (lt : ∃ w, f t w) : ∃ s t f, Plan G h s t f := by
  obtain ⟨g,hg,sub,prev,m⟩ := grow hf
  obtain ⟨x,hx⟩ := cs
  obtain ⟨w,hw⟩ := lt
  have st : s ≠ t := by
    rintro rfl
    have := (hf.2 x s hx).2.1
    have := (hf.2 s w hw).1
    omega
  refine ⟨s,t,g,deg,hub,⟨dh,hg.1⟩,hs,ht,st,⟨x,sub _ _ hx⟩,hg.2,m,
    Or.inr (Or.inl ⟨w,sub _ _ hw⟩),?_⟩
  intro y u v a b ne
  have k := prev y u v a b ne
  exact absurd (sep y u v k.1 k.2) ne

def Cubes (G : SimpleGraph V) (s : V) : Set V := {x | G.Adj s x ∧ d G x = 3}

theorem spoke (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G h) (dh : d G h = 4)
    (a : G.Adj h s) (ds : d G s = 4) : (Cubes G s).ncard = 3 := by
  have e : Cubes G s = G.neighborSet s \ {h} := by
    ext x
    change G.Adj s x ∧ d G x = 3 ↔ G.Adj s x ∧ x ≠ h
    refine ⟨fun k => ⟨k.1,fun e => ?_⟩,fun k => ⟨k.1,(deg x).resolve_right fun dx =>
      k.2 ((hub s x k.1 ds dx).resolve_left a.ne.symm)⟩⟩
    subst x
    have := k.2
    omega
  have := Set.ncard_sdiff_singleton_add_one (show h ∈ G.neighborSet s from a.symm) (Set.toFinite _)
  unfold d at ds
  rw [e]
  omega

def picks (G : SimpleGraph V) (S : Set V) (x u : V) := u ∈ S ∧ x ∈ Cubes G u

theorem picks_fam (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G h) (dh : d G h = 4)
    {S : Set V} (ok : ∀ u ∈ S, G.Adj h u ∧ d G u = 4) : Family G h (picks G S) := by
  refine ⟨fun x a => (ok h a.1).1.ne rfl,?_⟩
  rintro x u ⟨hu,a,dx⟩
  obtain ⟨b,du⟩ := ok u hu
  have e : {y | picks G S y u} = Cubes G u := Set.ext fun y =>
    ⟨fun k => k.2,fun k => ⟨hu,k⟩⟩
  exact ⟨dx,du,a.symm,by rw [e]; exact spoke deg hub dh b du⟩

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {h s t : V} {f : V → V → Prop}

theorem drop (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G h) (dh : d G h = 4)
    (hs : G.Adj h s) (st : s ≠ t) (hf : Family G h f) (cs : ∃ x, f x s)
    (only : ∀ x u v, f x u → f x v → u ≠ v → u = t ∨ v = t)
    {q w : V} (hq : G.Adj h q) (qw : f q w) (wt : w ≠ t) : ∃ s t f, Plan G h s t f := by
  let g := fun x u => f x u ∧ u ≠ t
  have fam : Family G h g := by
    refine ⟨fun x a => hf.1 x a.1,?_⟩
    rintro x u ⟨a,b⟩
    have eq : {y | g y u} = {y | f y u} := Set.ext fun y =>
      ⟨fun k => k.1,fun k => ⟨k,b⟩⟩
    rw [eq]
    exact hf.2 x u a
  have sep : Sep g := by
    rintro x u v ⟨a,b⟩ ⟨c,d⟩
    by_contra e
    exact d ((only x u v a c e).resolve_left b)
  obtain ⟨x,hx⟩ := cs
  exact withLeaf deg hub dh hs hq fam sep ⟨x,hx,st⟩ ⟨w,qw,wt⟩

theorem pairPlan (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G h) (dh : d G h = 4)
    (hs : G.Adj h s) (ht : G.Adj h t) (ds : d G s = 4) (dt : d G t = 4) (st : s ≠ t) :
    ∃ s t f, Plan G h s t f := by
  classical
  have sc := spoke deg hub dh hs ds
  have tc := spoke deg hub dh ht dt
  obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite (Cubes G s))).1 (by omega)
  obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite (Cubes G t))).1 (by omega)
  by_cases k : (Cubes G t \ Cubes G s).ncard ≤ 1
  · have hf := picks_fam deg hub dh (S := {s}) (by rintro u rfl; exact ⟨hs,ds⟩)
    obtain ⟨g,hg,sub,prev,m⟩ := grow hf
    refine ⟨s,t,g,deg,hub,⟨dh,hg.1⟩,hs,ht,st,⟨x,sub x s ⟨rfl,hx⟩⟩,hg.2,m,?_,?_⟩
    · by_cases e : ∃ z, g z t
      · exact Or.inl e
      refine Or.inr (Or.inr ⟨⟨dt,fun z a => e ⟨z,a⟩⟩,le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) k⟩)
      intro v hv
      exact ⟨⟨hv.1,hv.2.1⟩,fun vs => hv.2.2 s (sub v s ⟨rfl,vs⟩)⟩
    · intro v a b va vb ne
      obtain ⟨⟨ha,_⟩,⟨hb,_⟩⟩ := prev v a b va vb ne
      exact absurd (Eq.trans (show a = s from ha) (show b = s from hb).symm) ne
  have small : (Cubes G t ∩ Cubes G s).ncard ≤ 1 := by
    have eq : Cubes G t \ (Cubes G t ∩ Cubes G s) = Cubes G t \ Cubes G s := by
      ext u
      simp only [Set.mem_sdiff,Set.mem_inter_iff]
      tauto
    have a := Set.ncard_sdiff_add_ncard_of_subset
      (show Cubes G t ∩ Cubes G s ⊆ Cubes G t from Set.inter_subset_left) (Set.toFinite _)
    rw [eq] at a
    omega
  have hf := picks_fam deg hub dh (S := {s,t}) (by
    rintro u (rfl | rfl)
    · exact ⟨hs,ds⟩
    · exact ⟨ht,dt⟩)
  obtain ⟨g,hg,sub,prev,m⟩ := grow hf
  have cs : ∃ x, g x s := ⟨x,sub _ _ ⟨Or.inl rfl,hx⟩⟩
  have ct : ∃ x, g x t := ⟨y,sub _ _ ⟨Or.inr rfl,hy⟩⟩
  have both : ∀ v a b, g v a → g v b → a ≠ b →
      ((a = s ∧ b = t) ∨ (a = t ∧ b = s)) ∧ v ∈ Cubes G t ∩ Cubes G s := by
    intro v a b va vb ne
    obtain ⟨⟨ha,ka⟩,⟨hb,kb⟩⟩ := prev v a b va vb ne
    change a = s ∨ a = t at ha
    change b = s ∨ b = t at hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact absurd (h1.trans h2.symm) ne
    · exact ⟨Or.inl ⟨h1,h2⟩, h2 ▸ kb, h1 ▸ ka⟩
    · exact ⟨Or.inr ⟨h1,h2⟩, h1 ▸ ka, h2 ▸ kb⟩
    · exact absurd (h1.trans h2.symm) ne
  by_cases e : ∃ q w, G.Adj h q ∧ g q w
  · obtain ⟨q,w,hq,qw⟩ := e
    by_cases wt : w = t
    · refine drop deg hub dh ht st.symm hg ct ?_ hq qw (fun ws => st (ws.symm.trans wt))
      intro v a b va vb ne
      exact (both v a b va vb ne).1.imp And.left And.right
    · refine drop deg hub dh hs st hg cs ?_ hq qw wt
      intro v a b va vb ne
      exact (both v a b va vb ne).1.symm.imp And.left And.right
  refine ⟨s,t,g,deg,hub,⟨dh,hg.1⟩,hs,ht,st,cs,hg.2,m,Or.inl ct,?_⟩
  intro v a b va vb ne
  have ab := both v a b va vb ne
  exact ⟨ab.1,fun u us ut => (Set.ncard_le_one (Set.toFinite _)).1 small u
    (both u _ _ us ut st).2 v ab.2,fun q hq w qw => e ⟨q,w,hq,qw⟩⟩

theorem select (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G h) :
    (∃ A B, Dec G A B) ∨ ∃ s t f, Plan G h s t f := by
  classical
  by_cases e : ∃ u v, G.Adj u v ∧ d G u = 4 ∧ d G v = 4
  swap
  · left
    refine independent_two G deg (fun _ => none) ⟨by simp,by simp⟩ ?_
    intro u v uv du dv
    exact (e ⟨u,v,uv,du,dv⟩).elim
  have ex : d G h = 4 ∧ ∃ s, G.Adj h s ∧ d G s = 4 := by
    obtain ⟨u,v,a,du,dv⟩ := e
    rcases hub u v a du dv with rfl | rfl
    · exact ⟨du,v,a,dv⟩
    · exact ⟨dv,u,a.symm,du⟩
  obtain ⟨dh,s,hs,ds⟩ := ex
  by_cases k : ∃ t, G.Adj h t ∧ d G t = 4 ∧ s ≠ t
  · obtain ⟨t,ht,dt,st⟩ := k
    exact Or.inr (pairPlan deg hub dh hs ht ds dt st)
  left
  have sc := spoke deg hub dh hs ds
  let f : V → Option V := fun x => if x ∈ Cubes G s then some s else none
  have eq : ∀ x u, f x = some u ↔ x ∈ Cubes G s ∧ s = u := by
    intro x u
    by_cases b : x ∈ Cubes G s <;> simp [f,b]
  have fam : Fam G f := by
    constructor
    · intro x u a
      obtain ⟨b,rfl⟩ := (eq x u).1 a
      exact ⟨b.2,ds,b.1.symm⟩
    · intro x u a
      obtain ⟨b,rfl⟩ := (eq x u).1 a
      have : {y | f y = some s} = Cubes G s := Set.ext fun y => by simp [eq]
      rwa [this]
  obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite (Cubes G s))).1 (by omega)
  have cen : ∀ t, G.Adj h t → d G t = 4 → ∃ y, f y = some t := fun t ht dt =>
    ⟨x,(eq x t).2 ⟨hx,by_contra fun ne => k ⟨t,ht,dt,ne⟩⟩⟩
  refine independent_two G deg f fam ?_
  intro u v a du dv
  rcases hub u v a du dv with rfl | rfl
  · exact Or.inr (cen v a dv)
  · exact Or.inl (cen u a.symm du)

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {h s t : V} {f : V → V → Prop}
variable (p : Plan G h s t f)
include p

theorem Plan.no {u : V} (du : d G u = 4) (w : V) : ¬ f u w := fun a => by
  have := (p.fam u w a).1
  omega

theorem Plan.dJ_cen {x u : V} (a : f x u) : d (J G f) u = 1 := by
  have du := (p.fam x u a).2.1
  have sub : {y | f y u} ⊆ G.neighborSet u := fun y hy => (p.fam y u hy).2.2.1.symm
  have eq : (J G f).neighborSet u = G.neighborSet u \ {y | f y u} := by
    ext y
    change G.Adj u y ∧ ¬ f u y ∧ ¬ f y u ↔ G.Adj u y ∧ ¬ f y u
    simp [p.no du y]
  have := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
  rw [(p.fam x u a).2.2.2] at this
  unfold d at du ⊢
  rw [eq]
  omega

theorem Plan.survive {u v : V} (du : d G u = 4) (dv : d G v = 4) (a : G.Adj u v) :
    (J G f).Adj u v := ⟨a,p.no du v,p.no dv u⟩

theorem Plan.dJ_big {v : V} (b : Big G f v) : d (J G f) v = 3 := by
  rw [← b.1]
  refine d_congr fun y => ⟨fun a => a.1,fun a => ⟨a,b.2 y,fun k => ?_⟩⟩
  have := (p.fam y v k).2.1
  have := b.1
  omega

theorem Plan.free_adj {v : V} (fv : Free G f v) (y : V) : (J G f).Adj v y ↔ G.Adj v y :=
  ⟨fun a => a.1,fun a => ⟨a,p.no fv.1 y,fv.2 y⟩⟩

theorem Plan.dJ_free {v : V} (fv : Free G f v) : d (J G f) v = 4 :=
  (d_congr (p.free_adj fv)).trans fv.1

theorem Plan.leaf_sum {x u : V} (a : f x u) : d (J G f) x + {v | f x v}.ncard = 3 := by
  have dx := (p.fam x u a).1
  have sub : {v | f x v} ⊆ G.neighborSet x := fun v k => (p.fam x v k).2.2.1
  have eq : (J G f).neighborSet x = G.neighborSet x \ {v | f x v} := by
    ext v
    refine ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,fun b => ?_⟩⟩
    have := (p.fam v x b).2.1
    omega
  unfold d
  rw [eq, Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)]
  exact dx

theorem Plan.leaf_le {x u : V} (a : f x u) : d (J G f) x ≤ 2 := by
  have := p.leaf_sum a
  have pos : 0 < {v | f x v}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨u,a⟩
  omega

theorem Plan.ordinary {x u : V} (a : f x u) (uniq : ∀ v, f x v → v = u) : d (J G f) x = 2 := by
  have eq : {v | f x v} = {u} := Set.ext fun v =>
    ⟨uniq v,fun k => (show v = u from k).symm ▸ a⟩
  have := p.leaf_sum a
  rw [eq,Set.ncard_singleton] at this
  omega

theorem Plan.double {x : V} (a : f x s) (b : f x t) : d (J G f) x = 1 := by
  have eq : {v | f x v} = {s,t} := by
    ext v
    change f x v ↔ v = s ∨ v = t
    constructor
    · intro k
      by_cases vs : v = s
      · exact Or.inl vs
      exact (p.shared x v s k a vs).1.imp And.left And.left
    · rintro (rfl | rfl) <;> assumption
  have := p.leaf_sum a
  rw [eq,Set.ncard_pair p.ne] at this
  omega

theorem Plan.cases (v : V) : (∃ u, f v u) ∨ Big G f v ∨ (∃ x, f x v) ∨ Free G f v := by
  by_cases b : ∃ u, f v u
  · exact Or.inl b
  by_cases a : ∃ x, f x v
  · exact Or.inr (Or.inr (Or.inl a))
  rcases p.deg v with d | d
  · exact Or.inr (Or.inl ⟨d,fun u k => b ⟨u,k⟩⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨d,fun x k => a ⟨x,k⟩⟩))

theorem Plan.smallDeg {v : V} (dv : d (J G f) v ≤ 2) : ¬ Free G f v := by
  intro fv
  rw [p.dJ_free fv] at dv
  omega

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) (f : V → V → Prop) (H S T : V)

def Clear := ∀ y, G.Adj H y → y ≠ S → y ≠ T → ∀ u, ¬ f y u

def Grouped (v y : V) :=
  (v = H ∧ (y = S ∨ y = T)) ∨ (v ≠ H ∧ (Big G f y ∨ (v = T ∧ y = H)))

def Two (v : V) := Free G f v ∧ (v = H → Clear G f H S T) ∧
  {y | G.Adj v y ∧ Grouped G f H S T v y}.ncard = 2

open Classical in
noncomputable def side (u v : V) : Bool := decide (Two G f H S T u ∧ ¬ Grouped G f H S T u v)

def Node : SimpleGraph (V × Bool) where
  Adj p q := (J G f).Adj p.1 q.1 ∧ p.2 = side G f H S T p.1 q.1 ∧ q.2 = side G f H S T q.1 p.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun p h => (J G f).loopless.irrefl p.1 h.1⟩

noncomputable def hd (F : SimpleGraph V) (v : V) (i : Bool) : ℕ :=
  {y | F.Adj v y ∧ side G f H S T v y = i}.ncard
variable {G f H S T}

theorem hd_congr {F K : SimpleGraph V} {v : V} (i : Bool) (h : ∀ y, F.Adj v y ↔ K.Adj v y) :
    hd G f H S T F v i = hd G f H S T K v i :=
  congrArg Set.ncard (Set.ext fun y => and_congr_left fun _ => h y)

theorem hd_add (F : SimpleGraph V) (v : V) :
    hd G f H S T F v false + hd G f H S T F v true = d F v := by
  have e : F.neighborSet v = {y | F.Adj v y ∧ side G f H S T v y = false} ∪
      {y | F.Adj v y ∧ side G f H S T v y = true} := by
    ext y
    change F.Adj v y ↔ (F.Adj v y ∧ _) ∨ (F.Adj v y ∧ _)
    cases side G f H S T v y <;> simp
  unfold d hd
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  refine Set.disjoint_left.2 fun y h1 h2 => ?_
  have := h1.2.symm.trans h2.2
  simp at this

theorem hd_par {A B : SimpleGraph V} (h : Par (J G f) A B) (v : V) (i : Bool) :
    hd G f H S T A v i + hd G f H S T B v i = hd G f H S T (J G f) v i := by
  have e : {y | (J G f).Adj v y ∧ side G f H S T v y = i} = {y | A.Adj v y ∧ side G f H S T v y = i} ∪
      {y | B.Adj v y ∧ side G f H S T v y = i} := by
    ext y
    have := h.2 v y
    simp only [Set.mem_setOf_eq, Set.mem_union]
    tauto
  unfold hd
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  exact Set.disjoint_left.2 fun y h1 h2 => h.1 v y h1.1 h2.1

theorem side_not {u : V} (h : ¬ Two G f H S T u) (v : V) : side G f H S T u v = false := by
  simp [side, h]

theorem side_two {u : V} (h : Two G f H S T u) (v : V) : side G f H S T u v = false ↔ Grouped G f H S T u v := by
  simp [side, h]

theorem hd_not {v : V} (h : ¬ Two G f H S T v) (F : SimpleGraph V) :
    hd G f H S T F v false = d F v ∧ hd G f H S T F v true = 0 := by
  have t : hd G f H S T F v true = 0 := by
    unfold hd
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro y hy
    have := (side_not h y).symm.trans hy.2
    simp at this
  have := hd_add (G := G) (f := f) (H := H) (S := S) (T := T) F v
  omega

theorem not_two_of_three {v : V} (d3 : d G v = 3) : ¬ Two G f H S T v := fun k => by
  have := k.1.1
  omega

variable (c : Plan G H S T f)
include c

theorem Plan.hd_two {v : V} (k : Two G f H S T v) :
    hd G f H S T (J G f) v false = 2 ∧ hd G f H S T (J G f) v true = 2 := by
  have a : hd G f H S T (J G f) v false = 2 := by
    rw [← k.2.2]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    simp only [Set.mem_setOf_eq]
    rw [side_two k,c.free_adj k.1]
  have b := hd_add (G := G) (f := f) (H := H) (S := S) (T := T) (J G f) v
  rw [c.dJ_free k.1] at b
  omega

theorem Plan.hub_two (cl : Clear G f H S T) : Two G f H S T H := by
  refine ⟨c.hf,fun _ => cl,?_⟩
  have eq : {y | G.Adj H y ∧ Grouped G f H S T H y} = {S,T} := by
    ext y
    simp only [Set.mem_setOf_eq,Grouped,Set.mem_insert_iff,Set.mem_singleton_iff]
    have a := c.hs
    have b := c.ht
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨a,Or.inl ⟨trivial,Or.inl rfl⟩⟩
      · exact ⟨b,Or.inl ⟨trivial,Or.inr rfl⟩⟩
  rw [eq,Set.ncard_pair c.ne]

theorem Plan.cap {v : V} (vh : v ≠ H) (fv : Free G f v) :
    {y | G.Adj v y ∧ Grouped G f H S T v y}.ncard ≤ 2 := by
  by_cases vt : v = T
  · subst v
    have m : {y | G.Adj T y ∧ Big G f y}.ncard ≤ 1 := by
      rcases c.small with ⟨x,a⟩ | ⟨x,a⟩ | a
      · exact absurd a (fv.2 x)
      · exact absurd a (c.no fv.1 x)
      · exact a.2
    have sub : {y | G.Adj T y ∧ Grouped G f H S T T y} ⊆ insert H {y | G.Adj T y ∧ Big G f y} := by
      rintro y ⟨a,b⟩
      rcases b with ⟨e,_⟩ | ⟨_,b | ⟨_,e⟩⟩
      · exact absurd e vh
      · exact Or.inr ⟨a,b⟩
      · exact Or.inl e
    refine (Set.ncard_le_ncard sub (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by omega)
  · apply le_trans _ (c.mx v vh fv)
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro y ⟨a,b⟩
    exact ⟨a,by simpa [Grouped,vh,vt] using b⟩

theorem Plan.force {v x y : V} (vh : v ≠ H) (fv : Free G f v) (xy : x ≠ y)
    (a : G.Adj v x) (b : G.Adj v y) (gx : Grouped G f H S T v x) (gy : Grouped G f H S T v y) :
    Two G f H S T v := by
  refine ⟨fv,fun e => absurd e vh,le_antisymm (c.cap vh fv) ?_⟩
  rw [← Set.ncard_pair xy]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro u (rfl | rfl)
  · exact ⟨a,gx⟩
  · exact ⟨b,gy⟩

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V]

/- Admissible colourings -/

section Colour
variable (G : SimpleGraph V) (f : V → V → Prop) (H S T : V)

def Exc (A B : SimpleGraph V) (p : V × Bool) : Prop :=
  Even (hd G f H S T (J G f) p.1 p.2) ∧ hd G f H S T A p.1 p.2 ≠ hd G f H S T B p.1 p.2

structure Col (A B : SimpleGraph V) : Prop where
  par : Par (J G f) A B
  odd : ∀ v i, Odd (hd G f H S T (J G f) v i) →
    hd G f H S T A v i ≤ hd G f H S T B v i + 1 ∧ hd G f H S T B v i ≤ hd G f H S T A v i + 1
  lf : ∀ p, Exc G f H S T A B p → (∃ s, f p.1 s) ∧ ∃ y t, f y t ∧ (J G f).Adj p.1 y
  uniq : ∀ p q, (Node G f H S T).Reachable p q → Exc G f H S T A B p → Exc G f H S T A B q → p = q
  far : ∀ p q, (Node G f H S T).Reachable p q → Exc G f H S T A B p → Even (hd G f H S T (J G f) q.1 q.2)

variable {G f H S T}

theorem Exc.symm {A B : SimpleGraph V} {p : V × Bool} (h : Exc G f H S T A B p) : Exc G f H S T B A p :=
  ⟨h.1, h.2.symm⟩

theorem Col.symm {A B : SimpleGraph V} (h : Col G f H S T A B) : Col G f H S T B A :=
  ⟨h.par.symm, fun v i o => (h.odd v i o).symm, fun p e => h.lf p e.symm,
    fun p q r e k => h.uniq p q r e.symm k.symm, fun p q r e => h.far p q r e.symm⟩

variable (c : Plan G H S T f)
include c

theorem Col.free {A B : SimpleGraph V} (h : Col G f H S T A B) {s : V} (hs : d G s = 4) (i : Bool) :
    ¬ Exc G f H S T A B (s, i) := fun e => by
  obtain ⟨t, ht⟩ := (h.lf _ e).1
  exact c.no hs t ht

theorem Col.le_two {A B : SimpleGraph V} (h : Col G f H S T A B) (v : V) : d A v ≤ 2 := by
  have a := h.par.d_add v
  rcases c.cases v with ⟨s, hs⟩ | hb | ⟨x, hx⟩ | ⟨h4, hf⟩
  · have := c.leaf_le hs
    omega
  · have j := c.dJ_big hb
    have n := not_two_of_three (f := f) (H := H) (S := S) (T := T) hb.1
    have o := h.odd v false (by rw [(hd_not n _).1, j]; decide)
    rw [(hd_not n _).1, (hd_not n _).1] at o
    omega
  · have := c.dJ_cen hx
    omega
  · have ev : ∀ i, Even (hd G f H S T (J G f) v i) → hd G f H S T A v i = hd G f H S T B v i := fun i e => by
      by_contra k
      exact h.free c h4 i ⟨e, k⟩
    have sA := hd_add (G := G) (f := f) (H := H) (S := S) (T := T) A v
    by_cases t : Two G f H S T v
    · have k := c.hd_two t
      have p1 := hd_par (H := H) (S := S) (T := T) h.par v false
      have p2 := hd_par (H := H) (S := S) (T := T) h.par v true
      have e1 := ev false (by rw [k.1]; decide)
      have e2 := ev true (by rw [k.2]; decide)
      omega
    · have j := c.dJ_free ⟨h4,hf⟩
      have e1 := ev false (by rw [(hd_not t _).1, j]; decide)
      rw [(hd_not t _).1, (hd_not t _).1] at e1
      omega

theorem Col.paired {A B : SimpleGraph V} (h : Col G f H S T A B) {v x y : V}
    (k : Two G f H S T v) (xy : x ≠ y) (a : A.Adj v x) (b : A.Adj v y)
    (e : side G f H S T v x = side G f H S T v y) : False := by
  let i := side G f H S T v x
  have two : hd G f H S T (J G f) v i = 2 := by
    generalize i = j
    cases j
    · exact (c.hd_two k).1
    · exact (c.hd_two k).2
  have par := hd_par (H := H) (S := S) (T := T) h.par v i
  have atLeast : 2 ≤ hd G f H S T A v i := by
    rw [← Set.ncard_pair xy]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro z (rfl | rfl)
    · exact ⟨a,rfl⟩
    · exact ⟨b,e.symm⟩
  refine h.free c k.1.1 i ⟨?_,?_⟩
  · change Even (hd G f H S T (J G f) v i)
    rw [two]; decide
  · change hd G f H S T A v i ≠ hd G f H S T B v i
    omega

theorem Col.opposite {A B : SimpleGraph V} (h : Col G f H S T A B) (cl : Clear G f H S T)
    (a : A.Adj H S) (b : A.Adj H T) : False := by
  have k := c.hub_two cl
  exact h.paired c k c.ne a b (((side_two k S).2 (Or.inl ⟨rfl,Or.inl rfl⟩)).trans
    ((side_two k T).2 (Or.inl ⟨rfl,Or.inr rfl⟩)).symm)

theorem Col.block {A B : SimpleGraph V} (h : Col G f H S T A B) (U : Set V)
    (hU : ∀ v ∈ U, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A.Adj v x ∧ A.Adj v y) : ∀ v ∈ U, Big G f v := by
  have leafExc : ∀ v ∈ U, ∀ s, f v s → Exc G f H S T A B (v, false) := by
    intro v hv s hs
    obtain ⟨x, _, y, _, xy, vx, vy⟩ := hU v hv
    have t := two_le_d xy vx vy
    have j : d (J G f) v = 2 := le_antisymm (c.leaf_le hs) (t.trans (d_mono h.par.left v))
    have a := h.par.d_add v
    have n := not_two_of_three (f := f) (H := H) (S := S) (T := T) (c.fam v s hs).1
    refine ⟨?_, ?_⟩
    · change Even (hd G f H S T (J G f) v false)
      rw [(hd_not n _).1, j]; decide
    · change hd G f H S T A v false ≠ hd G f H S T B v false
      rw [(hd_not n _).1, (hd_not n _).1]
      omega
  have noLeaf : ∀ v ∈ U, ∀ s, ¬ f v s := by
    intro v hv s hs
    have e := leafExc v hv s hs
    obtain ⟨-, z, t, hz, vz⟩ := h.lf _ e
    change (J G f).Adj v z at vz
    have zU : z ∈ U := by
      obtain ⟨x, hx, y, hy, xy, vx, vy⟩ := hU v hv
      by_contra k
      exact xy (eq_of_d_le_two (c.leaf_le hs) vz (h.par.left vx) (h.par.left vy)
        (fun e => k (e ▸ hx)) (fun e => k (e ▸ hy)))
    have e' := leafExc z zU t hz
    have n1 := not_two_of_three (f := f) (H := H) (S := S) (T := T) (c.fam v s hs).1
    have n2 := not_two_of_three (f := f) (H := H) (S := S) (T := T) (c.fam z t hz).1
    have a : (Node G f H S T).Adj (v, false) (z, false) := ⟨vz, (side_not n1 _).symm, (side_not n2 _).symm⟩
    have := h.uniq _ _ a.reachable e e'
    exact vz.ne (congrArg Prod.fst this)
  have noCen : ∀ v ∈ U, ∀ x, ¬ f x v := by
    intro v hv x a
    obtain ⟨u,_,w,_,ne,b,d⟩ := hU v hv
    have := (two_le_d ne b d).trans (d_mono h.par.left v)
    rw [c.dJ_cen a] at this
    omega
  have notS : S ∉ U := fun k => by
    obtain ⟨x,a⟩ := c.cen
    exact noCen S k x a
  have other : ∀ v ∈ U, v ≠ H → (v = T ∨ H ∉ U) → Big G f v := by
    intro v hv vh cond
    rcases c.deg v with d3 | d4
    · exact ⟨d3,noLeaf v hv⟩
    exfalso
    have fr : Free G f v := ⟨d4,noCen v hv⟩
    have group : ∀ w ∈ U, A.Adj v w → Grouped G f H S T v w := by
      intro w hw a
      refine Or.inr ⟨vh,?_⟩
      rcases c.deg w with d | d
      · exact Or.inl ⟨d,noLeaf w hw⟩
      have wh := (c.hub _ _ (h.par.left a).1 d4 d).resolve_left vh
      exact Or.inr ⟨cond.resolve_right (fun n => n (wh ▸ hw)),wh⟩
    obtain ⟨x,hx,y,hy,xy,a,b⟩ := hU v hv
    have gx := group x hx a
    have gy := group y hy b
    have k := c.force vh fr xy (h.par.left a).1 (h.par.left b).1 gx gy
    exact h.paired c k xy a b (((side_two k x).2 gx).trans ((side_two k y).2 gy).symm)
  have notT : T ∉ U := by
    intro k
    have bt := other T k c.ht.ne.symm (Or.inl rfl)
    rcases c.small with ⟨x,a⟩ | ⟨x,a⟩ | a
    · exact noCen T k x a
    · exact noLeaf T k x a
    · have := a.1.1
      have := bt.1
      omega
  have notH : H ∉ U := by
    intro k
    obtain ⟨x,hx,y,hy,xy,a,b⟩ := hU H k
    have xs : x ≠ S := fun e => notS (e ▸ hx)
    have xt : x ≠ T := fun e => notT (e ▸ hx)
    have ys : y ≠ S := fun e => notS (e ▸ hy)
    have yt : y ≠ T := fun e => notT (e ▸ hy)
    have cl : Clear G f H S T := by
      intro w hw ws wt
      have sub : ({S,T,x,y} : Set V) ⊆ G.neighborSet H := by
        rintro u (rfl | rfl | rfl | rfl)
        · exact c.hs
        · exact c.ht
        · exact (h.par.left a).1
        · exact (h.par.left b).1
      have size : ({S,T,x,y} : Set V).ncard = 4 := by
        have st := c.ne
        simp [Set.ncard_insert_of_notMem, st, xs.symm, xt.symm, ys.symm, yt.symm, xy]
      have eq := Set.eq_of_subset_of_ncard_le sub (show d G H ≤ _ by rw [c.hf.1,size]) (Set.toFinite _)
      have mem : w ∈ ({S,T,x,y} : Set V) := eq.symm ▸ (show w ∈ G.neighborSet H from hw)
      rcases mem with rfl | rfl | rfl | rfl
      · exact absurd rfl ws
      · exact absurd rfl wt
      · exact noLeaf _ hx
      · exact noLeaf _ hy
    have k2 := c.hub_two cl
    apply h.paired c k2 xy a b
    simp [side,k2,Grouped,xs,xt,ys,yt]
  intro v hv
  exact other v hv (fun e => notH (e ▸ hv)) (Or.inr notH)

theorem Col.cycle_big {A B : SimpleGraph V} (h : Col G f H S T A B) {u : V} {w : A.Walk u u}
    (hw : w.IsCycle) : ∀ x ∈ w.support, Big G f x := by
  refine h.block c {x | x ∈ w.support} fun v hv => ?_
  obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hv
  exact ⟨y, w.snd_mem_support_of_mem_edges hy, z, w.snd_mem_support_of_mem_edges hz, yz,
    w.adj_of_mem_edges hy, w.adj_of_mem_edges hz⟩

end Colour
end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → V → Prop} {H S T : V}
variable (c : Plan G H S T f)
include c

theorem Col.move {A B : SimpleGraph V} (h : Col G f H S T A B) {v x : V} (bv : Big G f v)
    (bx : Big G f x) (vx : A.Adj v x) (dv : 2 ≤ d A v) (dx : 2 ≤ d A x) :
    Col G f H S T (A \ edge v x) (B ⊔ edge v x) := by
  have ne := vx.ne
  have par : Par (J G f) (A \ edge v x) (B ⊔ edge v x) := by
    refine ⟨fun s t h1 h2 => ?_, fun s t => ?_⟩
    · rcases h2 with h2 | h2
      · exact h.par.1 s t h1.1 h2
      · exact h1.2 h2
    · have := h.par.2 s t
      have k : (edge v x).Adj s t → A.Adj s t := by
        rw [edge_iff ne]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact vx
        · exact vx.symm
      rw [sdiff_adj, sup_adj]
      tauto
  have oA : ∀ w i, w ≠ v → w ≠ x → hd G f H S T (A \ edge v x) w i = hd G f H S T A w i := by
    intro w i wv wx
    refine hd_congr i fun y => ?_
    rw [sdiff_adj, edge_iff ne]
    tauto
  have oB : ∀ w i, w ≠ v → w ≠ x → hd G f H S T (B ⊔ edge v x) w i = hd G f H S T B w i := by
    intro w i wv wx
    refine hd_congr i fun y => ?_
    rw [sup_adj, edge_iff ne]
    tauto
  have e1 := d_sdiff_left vx
  have e2 := d_sdiff_right vx
  -- The colour degrees at the two big endpoints change from (2,1) to (1,2).
  have at' : ∀ w, Big G f w → 2 ≤ d A w → d (A \ edge v x) w + 1 = d A w →
      hd G f H S T (A \ edge v x) w false = 1 ∧ hd G f H S T (B ⊔ edge v x) w false = 2 ∧
      hd G f H S T (A \ edge v x) w true = 0 ∧ hd G f H S T (B ⊔ edge v x) w true = 0 := by
    intro w bw dw e
    have n := not_two_of_three (f := f) (H := H) (S := S) (T := T) bw.1
    have := h.le_two c w
    have p := par.d_add w
    have := c.dJ_big bw
    rw [(hd_not n _).1, (hd_not n _).1, (hd_not n _).2, (hd_not n _).2]
    omega
  have av := at' v bv dv e1
  have ax := at' x bx dx e2
  have ex : ∀ p, Exc G f H S T (A \ edge v x) (B ⊔ edge v x) p → Exc G f H S T A B p := by
    rintro ⟨w, i⟩ ⟨h1, h2⟩
    change Even (hd G f H S T (J G f) w i) at h1
    change hd G f H S T (A \ edge v x) w i ≠ hd G f H S T (B ⊔ edge v x) w i at h2
    have bad : ∀ w, Big G f w → (hd G f H S T (A \ edge v x) w false = 1 ∧
        hd G f H S T (B ⊔ edge v x) w false = 2 ∧ hd G f H S T (A \ edge v x) w true = 0 ∧
        hd G f H S T (B ⊔ edge v x) w true = 0) → Even (hd G f H S T (J G f) w i) →
        hd G f H S T (A \ edge v x) w i ≠ hd G f H S T (B ⊔ edge v x) w i → False := by
      intro w bw aw h1 h2
      cases i with
      | false =>
        rw [(hd_not (not_two_of_three (f := f) (H := H) (S := S) (T := T) bw.1) _).1, c.dJ_big bw] at h1
        exact absurd h1 (by decide)
      | true => exact h2 (aw.2.2.1.trans aw.2.2.2.symm)
    by_cases wv : w = v
    · subst wv
      exact (bad w bv av h1 h2).elim
    by_cases wx : w = x
    · subst wx
      exact (bad w bx ax h1 h2).elim
    rw [oA w i wv wx, oB w i wv wx] at h2
    exact ⟨h1, h2⟩
  refine ⟨par, ?_, fun p e => h.lf p (ex p e), fun p q r e k => h.uniq p q r (ex p e) (ex q k),
    fun p q r e => h.far p q r (ex p e)⟩
  intro w i o
  by_cases wv : w = v
  · subst wv
    cases i <;> omega
  by_cases wx : w = x
  · subst wx
    cases i <;> omega
  rw [oA w i wv wx, oB w i wv wx]
  exact h.odd w i o

theorem Col.acyclic {A B : SimpleGraph V} (h : Col G f H S T A B)
    (mx : ∀ A' B', Col G f H S T A' B' → rho A' + rho B' ≤ rho A + rho B) : A.IsAcyclic := by
  intro u w hw
  have big := h.cycle_big c hw
  have deg : ∀ x ∈ w.support, 2 ≤ d A x := by
    intro x hx
    obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hx
    exact two_le_d yz (w.adj_of_mem_edges hy) (w.adj_of_mem_edges hz)
  have dB : ∀ x ∈ w.support, d B x ≤ 1 := by
    intro x hx
    have := deg x hx
    have := h.par.d_add x
    have := c.dJ_big (big x hx)
    omega
  have hu := w.start_mem_support
  obtain ⟨y, z, yz, hy, hz⟩ := cycle_two hw hu
  have joined : ∀ y, s(u, y) ∈ w.edges → B.Reachable u y := by
    intro y hy
    have sy := w.snd_mem_support_of_mem_edges hy
    have a := w.adj_of_mem_edges hy
    by_contra k
    have m := mx _ _ (h.move c (big u hu) (big y sy) a (deg u hu) (deg y sy))
    have r1 := rho_del hw hy
    have r2 := rho_lt a.ne k
    omega
  have sy := w.snd_mem_support_of_mem_edges hy
  have sz := w.snd_mem_support_of_mem_edges hz
  exact yz (ends (h.symm.le_two c) (dB u hu) (dB y sy) (dB z sz) (w.adj_of_mem_edges hy).ne
    (w.adj_of_mem_edges hz).ne (joined y hy) (joined z hz))

theorem Col.exists_acyclic (ex : ∃ A B, Col G f H S T A B) :
    ∃ A B, Col G f H S T A B ∧ A.IsAcyclic ∧ B.IsAcyclic := by
  classical
  obtain ⟨A₀, B₀, h₀⟩ := ex
  obtain ⟨⟨A, B⟩, h, mx⟩ := Set.exists_max_image
    {q : SimpleGraph V × SimpleGraph V | Col G f H S T q.1 q.2} (fun q => rho q.1 + rho q.2)
    (Set.toFinite _) ⟨(A₀, B₀), h₀⟩
  refine ⟨A, B, h, h.acyclic c fun A' B' h' => mx (A', B') h', h.symm.acyclic c fun A' B' h' => ?_⟩
  have := mx (B', A') h'.symm
  change rho B' + rho A' ≤ rho A + rho B at this
  change rho A' + rho B' ≤ rho B + rho A
  omega

omit c

def swap (Z : Set (V × Bool)) (A B : SimpleGraph V) (hA : A ≤ J G f) (hB : B ≤ J G f)
    (cl : ∀ p q, (Node G f H S T).Adj p q → p ∈ Z → q ∈ Z) : SimpleGraph V where
  Adj u v := (A.Adj u v ∧ (u, side G f H S T u v) ∉ Z) ∨ (B.Adj u v ∧ (u, side G f H S T u v) ∈ Z)
  symm := ⟨fun u v h => by
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨h.symm, fun m => k (cl (v, side G f H S T v u) (u, side G f H S T u v)
        ⟨hA h.symm, rfl, rfl⟩ m)⟩
    · exact Or.inr ⟨h.symm, cl (u, side G f H S T u v) (v, side G f H S T v u) ⟨hB h, rfl, rfl⟩ k⟩⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact A.loopless.irrefl v h
    · exact B.loopless.irrefl v h⟩

open Classical in
theorem hd_swap {Z : Set (V × Bool)} {A B : SimpleGraph V} {hA : A ≤ J G f} {hB : B ≤ J G f}
    {cl : ∀ p q, (Node G f H S T).Adj p q → p ∈ Z → q ∈ Z} (v : V) (i : Bool) :
    hd G f H S T (swap Z A B hA hB cl) v i = if (v, i) ∈ Z then hd G f H S T B v i else hd G f H S T A v i := by
  by_cases h : (v, i) ∈ Z
  · rw [if_pos h]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h1 | h1, rfl⟩
      · exact absurd h h1.2
      · exact ⟨h1.1, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨Or.inr ⟨h1, h⟩, rfl⟩
  · rw [if_neg h]
    refine congrArg Set.ncard (Set.ext fun y => ?_)
    change ((_ ∧ _) ∨ (_ ∧ _)) ∧ _ ↔ _ ∧ _
    constructor
    · rintro ⟨h1 | h1, rfl⟩
      · exact ⟨h1.1, rfl⟩
      · exact absurd h1.2 h
    · rintro ⟨h1, rfl⟩
      exact ⟨Or.inl ⟨h1, h⟩, rfl⟩

theorem Col.swap {Z : Set (V × Bool)} {A B : SimpleGraph V} (h : Col G f H S T A B)
    (cl : ∀ p q, (Node G f H S T).Adj p q → p ∈ Z → q ∈ Z) :
    Col G f H S T (Stars.swap Z A B h.par.left h.par.right cl)
      (Stars.swap Z B A h.par.right h.par.left cl) := by
  have ex : ∀ p, Exc G f H S T (Stars.swap Z A B h.par.left h.par.right cl)
      (Stars.swap Z B A h.par.right h.par.left cl) p → Exc G f H S T A B p := by
    rintro ⟨v, i⟩ ⟨h1, h2⟩
    refine ⟨h1, fun k => h2 ?_⟩
    change hd G f H S T A v i = hd G f H S T B v i at k
    change hd G f H S T _ v i = hd G f H S T _ v i
    rw [hd_swap, hd_swap, k]
  refine ⟨⟨?_, ?_⟩, ?_, fun p e => h.lf p (ex p e), fun p q r e k => h.uniq p q r (ex p e) (ex q k),
    fun p q r e => h.far p q r (ex p e)⟩
  · rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact h.par.1 x y h1 k1
    · exact h2 k2
    · exact k2 h2
    · exact h.par.1 x y k1 h1
  · intro x y
    have := h.par.2 x y
    change _ ↔ ((_ ∧ _) ∨ (_ ∧ _)) ∨ ((_ ∧ _) ∨ (_ ∧ _))
    tauto
  · intro v i o
    have := h.odd v i o
    rw [hd_swap, hd_swap]
    split_ifs <;> omega

include c in
theorem Col.swap_acyclic {Z : Set (V × Bool)} {A B : SimpleGraph V} (h : Col G f H S T A B)
    (cl : ∀ p q, (Node G f H S T).Adj p q → p ∈ Z → q ∈ Z)
    (ev : ∀ p ∈ Z, Even (hd G f H S T (J G f) p.1 p.2)) (hA : A.IsAcyclic) :
    (Stars.swap Z A B h.par.left h.par.right cl).IsAcyclic := by
  intro u w hw
  have big := (h.swap cl).cycle_big c hw
  have t : ∀ e ∈ w.edges, e ∈ A.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have bx := big x (w.fst_mem_support_of_mem_edges he)
      have n := not_two_of_three (f := f) (H := H) (S := S) (T := T) bx.1
      rcases w.adj_of_mem_edges he with k | k
      · exact k.1
      · have := ev _ k.2
        change Even (hd G f H S T (J G f) x (side G f H S T x y)) at this
        rw [side_not n, (hd_not n _).1, c.dJ_big bx] at this
        exact absurd this (by decide)
  exact hA (w.transfer A t) (hw.transfer t)

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V]

/- Existence of an admissible colouring -/

section Exist
variable (G : SimpleGraph V) (f : V → V → Prop) (H S T : V)

def Ext : SimpleGraph (Option (V × Bool)) where
  Adj a b := match a, b with
    | none, none => False
    | none, some p => Odd (hd G f H S T (J G f) p.1 p.2)
    | some p, none => Odd (hd G f H S T (J G f) p.1 p.2)
    | some p, some q => (Node G f H S T).Adj p q
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact Adj.symm (G := Node G f H S T) h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact (Node G f H S T).loopless.irrefl _ h⟩

def down (F : SimpleGraph (Option (V × Bool))) : SimpleGraph V where
  Adj u v := u ≠ v ∧ F.Adj (some (u, side G f H S T u v)) (some (v, side G f H S T v u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G f H S T}

open Classical in
theorem d_ext {F : SimpleGraph (Option (V × Bool))} (hF : F ≤ Ext G f H S T) (p : V × Bool) :
    d F (some p) = hd G f H S T (down G f H S T F) p.1 p.2 + if F.Adj (some p) none then 1 else 0 := by
  let g : V → Option (V × Bool) := fun y => some (y, side G f H S T y p.1)
  have ig : Function.Injective g := fun x y h => by
    have := Option.some_inj.1 h
    exact congrArg Prod.fst this
  have e1 : g '' {y | (down G f H S T F).Adj p.1 y ∧ side G f H S T p.1 y = p.2} =
      {q | F.Adj (some p) q ∧ q ≠ none} := by
    ext q
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, by simp [g]⟩
      have := h1.2
      rw [h2] at this
      exact this
    · rintro ⟨h1, h2⟩
      cases q with
      | none => exact absurd rfl h2
      | some q =>
        obtain ⟨a1, a2, a3⟩ : (Node G f H S T).Adj p q := hF h1
        have k : g q.1 = some q := by
          change some (q.1, side G f H S T q.1 p.1) = some q
          rw [← a3]
        refine ⟨q.1, ⟨⟨a1.ne, ?_⟩, a2.symm⟩, k⟩
        rw [← a2, ← a3]
        exact h1
  have e2 : F.neighborSet (some p) = {q | F.Adj (some p) q ∧ q ≠ none} ∪
      {q | F.Adj (some p) none ∧ q = none} := by
    ext q
    change F.Adj (some p) q ↔ (F.Adj (some p) q ∧ q ≠ none) ∨ (F.Adj (some p) none ∧ q = none)
    by_cases h : q = none
    · subst h; simp
    · simp [h]
  have dis : Disjoint {q | F.Adj (some p) q ∧ q ≠ none} {q | F.Adj (some p) none ∧ q = none} :=
    Set.disjoint_left.2 fun q h1 h2 => h1.2 h2.2
  unfold d hd
  rw [e2, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), ← e1,
    Set.ncard_image_of_injective _ ig]
  congr 1
  by_cases h : F.Adj (some p) none
  · simp [h]
  · simp [h]

theorem down_ext : ∀ u v, (down G f H S T (Ext G f H S T)).Adj u v ↔ (J G f).Adj u v := fun u v =>
  ⟨fun h => h.2.1, fun h => ⟨h.ne, h, rfl, rfl⟩⟩

theorem even_some (p : V × Bool) : Even (d (Ext G f H S T) (some p)) := by
  classical
  rw [d_ext le_rfl, hd_congr p.2 (down_ext p.1)]
  by_cases h : Odd (hd G f H S T (J G f) p.1 p.2)
  · rw [if_pos (show (Ext G f H S T).Adj (some p) none from h)]
    exact h.add_odd odd_one
  · rw [if_neg (show ¬ (Ext G f H S T).Adj (some p) none from h), add_zero]
    exact Nat.not_odd_iff_even.1 h

theorem d_node (p : V × Bool) : d (Node G f H S T) p = hd G f H S T (J G f) p.1 p.2 := by
  have ig : Function.Injective fun y : V => (y, side G f H S T y p.1) :=
    fun x y h => congrArg Prod.fst h
  unfold d hd
  rw [← Set.ncard_image_of_injective _ ig]
  refine congrArg Set.ncard (Set.ext fun q => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q.1, ⟨h1, h2.symm⟩, Prod.ext rfl h3.symm⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2.symm, rfl⟩

theorem even_none : Even (d (Ext G f H S T) none) := by
  classical
  have h := (Node G f H S T).even_card_odd_degree_vertices
  have e : (Ext G f H S T).neighborSet none =
      some '' ((Finset.univ.filter fun p => Odd ((Node G f H S T).degree p) : Finset (V × Bool)) :
        Set (V × Bool)) := by
    ext q
    cases q with
    | none =>
      constructor
      · intro h; exact h.elim
      · rintro ⟨p, _, h⟩; simp at h
    | some p =>
      have k : (Node G f H S T).degree p = hd G f H S T (J G f) p.1 p.2 := by
        rw [← d_node]
        unfold d
        rw [Set.ncard_eq_toFinset_card', ← (Node G f H S T).neighborFinset_def,
          (Node G f H S T).card_neighborFinset_eq_degree]
      constructor
      · intro h
        refine ⟨p, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter, k]
        exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨q, hq, h⟩
        obtain rfl := Option.some_inj.1 h
        rw [Finset.mem_coe, Finset.mem_filter, k] at hq
        exact hq.2
  unfold d
  rw [e, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_coe_finset]
  exact h

theorem Plan.hub_safe (c : Plan G H S T f) {u : Option (V × Bool)}
    (nn : ¬ (Ext G f H S T).Reachable u none)
    {p q : V × Bool} (r : (Ext G f H S T).Reachable u (some p))
    (a : (Node G f H S T).Adj p q) (ph : p.1 = H) :
    ∀ v, ¬ f q.1 v := by
  obtain ⟨x,hx⟩ := c.cen
  have ds := (c.fam x S hx).2.1
  have sep : side G f H S T H q.1 ≠ side G f H S T H S := by
    intro e
    have ns : ¬ Two G f H S T S := fun k => k.1.2 x hx
    have b : (Ext G f H S T).Adj (some p) (some (S,false)) := by
      change (Node G f H S T).Adj p (S,false)
      refine ⟨?_,?_,?_⟩
      · change (J G f).Adj p.1 S
        rw [ph]
        exact c.survive c.hf.1 ds c.hs
      · change p.2 = side G f H S T p.1 S
        rw [a.2.1,ph,e]
      · exact (side_not ns _).symm
    have k : (Ext G f H S T).Adj (some (S,false)) none := by
      change Odd (hd G f H S T (J G f) S false)
      rw [(hd_not ns _).1,c.dJ_cen hx]; decide
    exact nn ((r.trans b.reachable).trans k.reachable)
  have t : Two G f H S T H := by
    by_contra k
    exact sep ((side_not k _).trans (side_not k _).symm)
  have g := (side_two t S).2 (Or.inl ⟨rfl,Or.inl rfl⟩)
  have ne : ¬ (q.1 = S ∨ q.1 = T) := fun k =>
    sep (((side_two t q.1).2 (Or.inl ⟨rfl,k⟩)).trans g.symm)
  exact t.2.1 rfl q.1 (ph ▸ a.1.1) (not_or.1 ne).1 (not_or.1 ne).2

theorem Plan.exists_col (c : Plan G H S T f) : ∃ A B, Col G f H S T A B := by
  classical
  let Target : Set (Option (V × Bool)) := {o | o = none ∨ (¬ (Ext G f H S T).Reachable o none ∧
    ∃ p, o = some p ∧ (∃ s, f p.1 s) ∧ ∃ y t, f y t ∧ (J G f).Adj p.1 y)}
  have hT : ∀ (u : Option (V × Bool)) (p : (Ext G f H S T).Walk u u), Odd p.length →
      ∃ w ∈ Target, (Ext G f H S T).Reachable u w := by
    intro u w ho
    by_contra no
    have nn : ¬ (Ext G f H S T).Reachable u none := fun r => no ⟨none, Or.inl rfl, r⟩
    let cl : Option (V × Bool) → Prop := fun o => ∃ p, o = some p ∧ ((∃ s, f p.1 s) ∨ p.1 = H)
    have key := (walk_parity cl w ?_).2 Iff.rfl
    · exact (Nat.not_even_iff_odd.2 ho) key
    intro x y rx xy
    have ry : (Ext G f H S T).Reachable u y := rx.trans xy.reachable
    cases x with
    | none => exact absurd rx nn
    | some p =>
    cases y with
    | none => exact absurd ry nn
    | some q =>
    have pq : (Node G f H S T).Adj p q := xy
    have ev : ∀ p, (Ext G f H S T).Reachable u (some p) → ¬ Odd (hd G f H S T (J G f) p.1 p.2) := by
      intro p r o
      have a : (Ext G f H S T).Adj (some p) none := o
      exact nn (r.trans a.reachable)
    have four : ∀ p q, (Ext G f H S T).Reachable u (some p) → (Node G f H S T).Adj p q →
        ¬ cl (some p) → d G p.1 = 4 ∧ p.1 ≠ H := by
      intro p q r a nc
      refine ⟨?_,fun e => nc ⟨p,rfl,Or.inr e⟩⟩
      rcases c.deg p.1 with h3 | h4
      · exfalso
        have n := not_two_of_three (f := f) (H := H) (S := S) (T := T) h3
        have b : Big G f p.1 := ⟨h3,fun s hs => nc ⟨p,rfl,Or.inl ⟨s,hs⟩⟩⟩
        have o := ev p r
        rw [a.2.1, side_not n, (hd_not n _).1, c.dJ_big b] at o
        exact o (by decide)
      · exact h4
    constructor
    · rintro ⟨p',e,hp⟩ ⟨q',e',hq⟩
      obtain rfl := Option.some_inj.1 e
      obtain rfl := Option.some_inj.1 e'
      rcases hp with ⟨s,hs⟩ | ph <;> rcases hq with ⟨t,ht⟩ | qh
      · exact no ⟨some p,Or.inr ⟨fun r => nn (rx.trans r),p,rfl,⟨s,hs⟩,q.1,t,ht,pq.1⟩,rx⟩
      · exact c.hub_safe nn ry pq.symm qh s hs
      · exact c.hub_safe nn rx pq ph t ht
      · exact pq.1.ne (ph.trans qh.symm)
    · intro nq
      by_contra np
      have hp := four p q rx pq np
      have hq := four q p ry pq.symm nq
      exact hq.2 ((c.hub _ _ pq.1.1 hp.1 hq.1).resolve_left hp.2)
  have evE : ∀ x, Even (d (Ext G f H S T) x) := fun x => by
    cases x with
    | none => exact even_none
    | some p => exact even_some p
  obtain ⟨P, Q, par, inT, un⟩ := splitT _ (Ext G f H S T) rfl evE Target hT
  have hP := par.left
  have hQ := par.right
  have parJ : Par (J G f) (down G f H S T P) (down G f H S T Q) := by
    refine ⟨fun x y h1 h2 => par.1 _ _ h1.2 h2.2, fun x y => ?_⟩
    rw [← down_ext]
    have := par.2 (some (x, side G f H S T x y)) (some (y, side G f H S T y x))
    change (x ≠ y ∧ _) ↔ (x ≠ y ∧ _) ∨ (x ≠ y ∧ _)
    tauto
  have dP := d_ext hP
  have dQ := d_ext hQ
  -- The two degrees in the augmented graph differ at any unbalanced even copy.
  have ex : ∀ p, Exc G f H S T (down G f H S T P) (down G f H S T Q) p → d P (some p) ≠ d Q (some p) := by
    intro p h
    have o : ¬ (Ext G f H S T).Adj (some p) none := fun k => (Nat.not_odd_iff_even.2 h.1) k
    rw [dP, dQ, if_neg fun k => o (hP k), if_neg fun k => o (hQ k)]
    exact h.2
  have lift : ∀ {p q}, (Node G f H S T).Reachable p q → (Ext G f H S T).Reachable (some p) (some q) := by
    rintro p q ⟨w⟩
    exact ⟨w.map (⟨some, fun h => h⟩ : Node G f H S T →g Ext G f H S T)⟩
  have exT : ∀ p, Exc G f H S T (down G f H S T P) (down G f H S T Q) p → ¬ (Ext G f H S T).Reachable (some p) none ∧
      (∃ s, f p.1 s) ∧ ∃ y t, f y t ∧ (J G f).Adj p.1 y := by
    intro p h
    rcases inT _ (ex p h) with k | ⟨k1, q, k2, k3⟩
    · simp at k
    · obtain rfl := Option.some_inj.1 k2
      exact ⟨k1, k3⟩
  refine ⟨down G f H S T P, down G f H S T Q, parJ, ?_, fun p h => (exT p h).2, ?_, ?_⟩
  · intro v i o
    have a : (Ext G f H S T).Adj (some (v, i)) none := o
    have b : d P (some (v, i)) = d Q (some (v, i)) := by
      by_contra k
      rcases inT _ k with k | ⟨k1, _⟩
      · simp at k
      · exact k1 a.reachable
    rw [dP, dQ] at b
    change hd G f H S T _ v i + _ = hd G f H S T _ v i + _ at b
    split_ifs at b <;> omega
  · intro p q r h1 h2
    exact Option.some_inj.1 (un _ _ (lift r) (ex p h1) (ex q h2))
  · intro p q r h
    by_contra o
    rw [Nat.not_even_iff_odd] at o
    have a : (Ext G f H S T).Adj (some q) none := o
    exact (exT p h).1 ((lift r).trans a.reachable)

end Exist
end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → V → Prop} {H S T : V}

def Hit (E g : V → Prop) (A B : SimpleGraph V) (x : V) :=
  (E x → (g x → d A x = 2 ∧ d B x = 0) ∧ (¬ g x → d A x = 0 ∧ d B x = 2)) ∧
  (¬ E x → d A x = 1 ∧ d B x = 1)

def Flexible (K : SimpleGraph V) (E : V → Prop) (r : V → ℕ) : Prop :=
  ∀ g : V → Prop, ∃ A B, Dec K A B ∧ (∀ v, d K v = 1 → d A v = r v) ∧
    ∀ v, d K v = 2 → Hit E g A B v

variable (c : Plan G H S T f)
include c

theorem Col.flex {A B : SimpleGraph V} (h : Col G f H S T A B) (acA : A.IsAcyclic)
    (acB : B.IsAcyclic) :
    Flexible (J G f) (fun x => d (J G f) x = 2 ∧ d A x ≠ d B x) (d A) := by
  classical
  intro g
  let E := fun x => d (J G f) x = 2 ∧ d A x ≠ d B x
  let W := fun x => E x ∧ ¬ (g x ↔ d A x = 2)
  let Z : Set (V × Bool) := {q | ∃ x, W x ∧ (Node G f H S T).Reachable (x, false) q}
  have cl : ∀ p q, (Node G f H S T).Adj p q → p ∈ Z → q ∈ Z := by
    rintro p q a ⟨x, h1, h2⟩
    exact ⟨x, h1, h2.trans a.reachable⟩
  have n2 : ∀ x, d (J G f) x ≤ 2 → ¬ Two G f H S T x :=
    fun _ dx k => c.smallDeg dx k.1
  have exc : ∀ x, E x → Exc G f H S T A B (x, false) := by
    intro x hE
    have n := n2 x hE.1.le
    refine ⟨?_, ?_⟩
    · change Even (hd G f H S T (J G f) x false)
      rw [(hd_not n _).1, hE.1]; decide
    · change hd G f H S T A x false ≠ hd G f H S T B x false
      rw [(hd_not n _).1, (hd_not n _).1]
      exact hE.2
  have ev : ∀ p ∈ Z, Even (hd G f H S T (J G f) p.1 p.2) := by
    rintro p ⟨x, ⟨hE, _⟩, r⟩
    exact h.far _ _ r (exc x hE)
  have h' := h.swap cl
  have a1 := h.swap_acyclic c cl ev acA
  have a2 := h.symm.swap_acyclic c cl ev acB
  refine ⟨_,_,⟨⟨a1,h'.le_two c⟩,⟨a2,h'.symm.le_two c⟩,h'.par.1,h'.par.2⟩,?_⟩
  have dnot : ∀ v, ¬ Two G f H S T v → (v, false) ∉ Z →
      d (Stars.swap Z A B h.par.left h.par.right cl) v = d A v ∧
      d (Stars.swap Z B A h.par.right h.par.left cl) v = d B v := by
    intro v n k
    constructor <;> rw [← (hd_not n _).1, hd_swap, if_neg k, (hd_not n _).1]
  have dyes : ∀ v, ¬ Two G f H S T v → (v, false) ∈ Z →
      d (Stars.swap Z A B h.par.left h.par.right cl) v = d B v ∧
      d (Stars.swap Z B A h.par.right h.par.left cl) v = d A v := by
    intro v n k
    constructor <;> rw [← (hd_not n _).1, hd_swap, if_pos k, (hd_not n _).1]
  constructor
  · intro s ds
    have ns := n2 s (by omega)
    have sZ : (s, false) ∉ Z := fun k => by
      have := ev _ k
      change Even (hd G f H S T (J G f) s false) at this
      rw [(hd_not ns _).1,ds] at this
      exact absurd this (by decide)
    exact (dnot s ns sZ).1
  intro y hy
  have ny := n2 y hy.le
  have sum := (h.par.d_add y).trans hy
  constructor
  · intro hE
    have mem : (y, false) ∈ Z ↔ W y := by
      constructor
      · rintro ⟨z, wz, r⟩
        have := h.uniq _ _ r (exc z wz.1) (exc y hE)
        obtain rfl : z = y := congrArg Prod.fst this
        exact wz
      · intro w
        exact ⟨y,w,Reachable.refl _⟩
    have hE' : d A y ≠ d B y := hE.2
    by_cases k : (y, false) ∈ Z
    · have w := (mem.1 k).2
      rw [(dyes y ny k).1, (dyes y ny k).2]
      constructor
      · intro t
        have : ¬ d A y = 2 := fun e => w ⟨fun _ => e, fun _ => t⟩
        omega
      · intro t
        have : d A y = 2 := by
          by_contra e
          exact w ⟨fun k => absurd k t, fun k => absurd k e⟩
        omega
    · have w : g y ↔ d A y = 2 := by
        by_contra w
        exact k (mem.2 (⟨hE,w⟩))
      rw [(dnot y ny k).1, (dnot y ny k).2]
      constructor
      · intro t
        have := w.1 t
        omega
      · intro t
        have : ¬ d A y = 2 := fun e => t (w.2 e)
        omega
  · intro hE
    have hE' : d A y = d B y := by_contra fun ne => hE ⟨hy,ne⟩
    by_cases k : (y, false) ∈ Z
    · rw [(dyes y ny k).1, (dyes y ny k).2]
      omega
    · rw [(dnot y ny k).1, (dnot y ny k).2]
      omega

theorem Col.diff {A B : SimpleGraph V} (h : Col G f H S T A B) {x : V}
    (a : f x S) (b : f x T) : d A S ≠ d A T := by
  have cl : Clear G f H S T := fun y hy _ _ => (c.shared x S T a b c.ne).2.2 y hy
  have adjS := c.survive c.hf.1 (c.fam x S a).2.1 c.hs
  have adjT := c.survive c.hf.1 (c.fam x T b).2.1 c.ht
  have sumS := (h.par.d_add S).trans (c.dJ_cen a)
  have sumT := (h.par.d_add T).trans (c.dJ_cen b)
  intro e
  rcases (h.par.2 H S).1 adjS with s | s <;> rcases (h.par.2 H T).1 adjT with t | t
  · exact h.opposite c cl s t
  · have := d_pos s.symm
    have := d_pos t.symm
    omega
  · have := d_pos s.symm
    have := d_pos t.symm
    omega
  · exact h.symm.opposite c cl s t

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → V → Prop} {H S T : V}

theorem finishFn {f : V → Option V} (fam : Fam G f) (E : V → Prop) (r : V → ℕ)
    (ok : Flexible (Ten.J G f) E r) : ∃ A B, Dec G A B := by
  classical
  have wish : ∀ s, ∃ g : V → Prop, ∀ y, f y = some s → ∀ A' B' : SimpleGraph V,
      d A' s = r s → d A' s + d B' s = 1 →
      (∀ x, f x = some s → (E x → (g x → d A' x = 2 ∧ d B' x = 0) ∧
        (¬ g x → d A' x = 0 ∧ d B' x = 2)) ∧ (¬ E x → d A' x = 1 ∧ d B' x = 1)) →
      Ready f A' B' s := by
    intro s
    by_cases ex : ∃ x, f x = some s
    swap
    · exact ⟨fun _ => True, fun y k => absurd ⟨y, k⟩ ex⟩
    obtain ⟨x₀, hx₀⟩ := ex
    obtain ⟨a, b, e, ab, ae, be, he⟩ := Set.ncard_eq_three.1 (fam.2 x₀ s hx₀)
    have fib : ∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = e := fun x => by
      have : x ∈ {y | f y = some s} ↔ x ∈ ({a, b, e} : Set V) := by rw [he]
      simpa using this
    obtain ⟨g, hg⟩ := demand E ab ae be
    have fin : ∀ A' B' : SimpleGraph V, (Side A' B' a b e ∨ Side A' B' b a e ∨ Side A' B' e a b ∨
        Side A' B' a e b ∨ Side A' B' b e a) → ∃ a b e, (∀ x, f x = some s ↔ x = a ∨ x = b ∨ x = e) ∧
          a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ Side A' B' a b e := by
      rintro A' B' (k | k | k | k | k)
      · exact ⟨a, b, e, fib, ab, ae, be, k⟩
      · exact ⟨b, a, e, fun x => by rw [fib]; tauto, ab.symm, be, ae, k⟩
      · exact ⟨e, a, b, fun x => by rw [fib]; tauto, ae.symm, be.symm, ab, k⟩
      · exact ⟨a, e, b, fun x => by rw [fib]; tauto, ae, ab, be.symm, k⟩
      · exact ⟨b, e, a, fun x => by rw [fib]; tauto, be, ab.symm, ae.symm, k⟩
    by_cases sA : r s = 1
    · refine ⟨g, fun _ _ A' B' k1 k2 k3 => ?_⟩
      obtain ⟨a, b, e, w1, w2, w3, w4, w5⟩ := fin A' B' (hg A' B' fun x hx => by
        have k := k3 x ((fib x).2 hx)
        refine ⟨fun hE => ⟨fun t => ((k.1 hE).1 t).2, fun t => ((k.1 hE).2 t).1⟩, k.2, ?_⟩
        by_cases hE : E x
        · by_cases t : g x
          · have := (k.1 hE).1 t; omega
          · have := (k.1 hE).2 t; omega
        · have := k.2 hE; omega)
      exact ⟨a, b, e, w1, w2, w3, w4, Or.inl ⟨by omega, by omega, w5⟩⟩
    · refine ⟨fun x => ¬ g x, fun _ _ A' B' k1 k2 k3 => ?_⟩
      obtain ⟨a, b, e, w1, w2, w3, w4, w5⟩ := fin B' A' (hg B' A' fun x hx => by
        have k := k3 x ((fib x).2 hx)
        refine ⟨fun hE => ⟨fun t => ((k.1 hE).2 (fun n => n t)).1, fun t => ((k.1 hE).1 t).2⟩,
          fun hE => (k.2 hE).symm, ?_⟩
        by_cases hE : E x
        · by_cases t : g x
          · have := (k.1 hE).2 (fun n => n t); omega
          · have := (k.1 hE).1 t; omega
        · have := k.2 hE; omega)
      exact ⟨a, b, e, w1, w2, w3, w4, Or.inr ⟨by omega, by omega, w5⟩⟩
  choose g hg using wish
  let w := fun x => ∃ s, f x = some s ∧ g s x
  obtain ⟨A,B,D,cen,hit⟩ := ok w
  refine serve_all G _ f rfl fam.1 A B D ?_
  intro x s hx
  have none : ∀ v, d G v = 4 → f v = none := by
    intro v dv
    cases k : f v with
    | none => rfl
    | some u =>
      have := (fam.1 v u k).1
      omega
  have ds := (fam.1 x s hx).2.1
  have one : d (Ten.J G f) s = 1 := by
    have e : (Ten.J G f).neighborSet s = G.neighborSet s \ {y | f y = some s} := by
      ext y
      change G.Adj s y ∧ f s ≠ some y ∧ f y ≠ some s ↔ G.Adj s y ∧ ¬ f y = some s
      rw [none s ds]
      simp
    have sub : {y | f y = some s} ⊆ G.neighborSet s := fun y hy => (fam.1 y s hy).2.2.symm
    have := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
    have h3 := fam.2 x s hx
    unfold d at ds ⊢
    rw [e]
    omega
  refine hg s x hx A B (cen s one) ((D.d_add s).trans one) ?_
  intro y hy
  have two : d (Ten.J G f) y = 2 := by
    have l := fam.1 y s hy
    have e : (Ten.J G f).neighborSet y = G.neighborSet y \ {s} := by
      ext v
      change G.Adj y v ∧ f y ≠ some v ∧ f v ≠ some y ↔ G.Adj y v ∧ ¬ v = s
      have k : f v ≠ some y := fun a => by
        have := (fam.1 v y a).2.1
        have := l.1
        omega
      rw [hy, ne_eq, Option.some_inj]
      tauto
    have := Set.ncard_sdiff_singleton_add_one (show s ∈ G.neighborSet y from l.2.2) (Set.toFinite _)
    have l1 := l.1
    unfold d at l1 ⊢
    rw [e]
    omega
  have k := hit y two
  have eq : w y ↔ g s y := by simp [w,hy]
  unfold Hit at k
  rwa [eq] at k

theorem finish (hf : Family G H f) (sep : Sep f) {E : V → Prop} {r : V → ℕ}
    (ok : Flexible (J G f) E r) : ∃ A B, Dec G A B := by
  classical
  let g : V → Option V := fun x => if h : ∃ s, f x s then some h.choose else none
  have eq : ∀ x s, g x = some s ↔ f x s := by
    intro x s
    by_cases k : ∃ s, f x s
    · have e : g x = some k.choose := dif_pos k
      rw [e,Option.some_inj]
      exact ⟨fun q => q ▸ k.choose_spec, fun a => sep x _ _ k.choose_spec a⟩
    · have e : g x = none := dif_neg k
      rw [e]
      exact ⟨by simp,fun a => absurd ⟨s,a⟩ k⟩
  have fam : Fam G g := by
    constructor
    · intro x s a
      have b := hf.2 x s ((eq _ _).1 a)
      exact ⟨b.1,b.2.1,b.2.2.1⟩
    · intro x s a
      have fib : {y | g y = some s} = {y | f y s} := Set.ext fun y => eq y s
      rw [fib]
      exact (hf.2 x s ((eq _ _).1 a)).2.2.2
  have same : Ten.J G g = J G f := by
    ext u v
    change G.Adj u v ∧ g u ≠ some v ∧ g v ≠ some u ↔ G.Adj u v ∧ ¬ f u v ∧ ¬ f v u
    simp only [ne_eq,eq]
  apply finishFn fam E r
  rwa [same]

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → V → Prop} {H S T : V}

theorem serveFirst {K A B : SimpleGraph V} {s y z₁ z₂ : V} (h : Dec K A B) (sy : s ≠ y)
    (s1 : s ≠ z₁) (s2 : s ≠ z₂) (y1 : y ≠ z₁) (y2 : y ≠ z₂) (z12 : z₁ ≠ z₂)
    (ny : ¬ K.Adj s y) (n1 : ¬ K.Adj s z₁) (n2 : ¬ K.Adj s z₂)
    (As : d A s = 1) (Bs : d B s = 0) (Ay : d A y ≤ 1) (B1 : d B z₁ ≤ 1) (A2 : d A z₂ = 1) (B2 : d B z₂ = 0)
    (ry : ¬ A.Reachable s y) (rz : ¬ B.Reachable z₁ z₂) :
    ∃ A' B', Dec (K ⊔ edge s y ⊔ edge s z₁ ⊔ edge s z₂) A' B' ∧
      d A' z₂ = 1 ∧ d B' z₂ = 1 ∧
      ∀ v, v ≠ s → v ≠ y → v ≠ z₁ → v ≠ z₂ → d A' v = d A v ∧ d B' v = d B v := by
  have e1 := h.add sy ny (lf_sup sy h.1 (by omega) Ay ry)
  have m1 : ¬ (K ⊔ edge s y).Adj s z₁ := by
    rintro (k | k)
    · exact n1 k
    · rcases (edge_iff sy).1 k with k | k
      · exact y1 k.2.symm
      · exact sy k.1
  have l1 : IsLinearForest (B ⊔ edge s z₁) := lf_sup s1 h.2.1 (by omega) B1 fun r => by
    have := reach_pos s1 r
    omega
  have e2 := (e1.symm.add s1 m1 l1)
  have m2 : ¬ (K ⊔ edge s y ⊔ edge s z₁).Adj s z₂ := by
    rintro ((k | k) | k)
    · exact n2 k
    · rcases (edge_iff sy).1 k with k | k
      · exact y2 k.2.symm
      · exact sy k.1
    · rcases (edge_iff s1).1 k with k | k
      · exact z12 k.2.symm
      · exact s1 k.1
  have noB : ∀ x, ¬ B.Adj s x := fun x k => by
    have := d_pos k
    omega
  have l2 : IsLinearForest (B ⊔ edge s z₁ ⊔ edge s z₂) := by
    refine lf_sup s2 l1 ?_ ?_ fun r => ?_
    · have := d_sup_le B s1 s
      omega
    · rw [d_sup_of_ne B s1 s2.symm z12.symm]
      omega
    · have := reach_closed (fun v => v = s ∨ B.Reachable z₁ v) ?_ r (Or.inl rfl)
      · rcases this with k | k
        · exact s2 k.symm
        · exact rz k
      · rintro x v (k | k) hx
        · rcases hx with rfl | hx
          · exact absurd k (noB v)
          · exact Or.inr (hx.trans k.reachable)
        · rcases (edge_iff s1).1 k with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr (Reachable.refl _)
          · exact Or.inl rfl
  have e3 := (e2.add s2 m2 l2).symm
  refine ⟨_, _, e3, ?_, ?_, fun v vs vy v1 v2 => ⟨?_, ?_⟩⟩
  · rw [d_sup_of_ne _ sy s2.symm y2.symm,A2]
  · have e := d_new (B ⊔ edge s z₁) s2 (fun a => m2 ((e2.2.2.2 _ _).2 (Or.inl a))) z₂
    rw [sup_comm (edge s z₂),if_neg s2.symm,if_pos rfl,d_sup_of_ne _ s1 s2.symm z12.symm,B2] at e
    omega
  · exact d_sup_of_ne A sy vs vy
  · rw [d_sup_of_ne _ s2 vs v2, d_sup_of_ne _ s1 vs v1]

theorem firstWish (E : V → Prop) {a b : V} (ab : a ≠ b) :
    ∃ g : V → Prop, ∀ (A B : SimpleGraph V) (s : V), IsLinearForest A → d A s = 1 →
      s ≠ a → s ≠ b → Hit E g A B a → Hit E g A B b →
      (d A a ≤ 1 ∧ d B b ≤ 1 ∧ ¬ A.Reachable s a) ∨
      (d A b ≤ 1 ∧ d B a ≤ 1 ∧ ¬ A.Reachable s b) := by
  by_cases ea : E a
  · refine ⟨fun v => v = b, fun A B s _ _ sa _ ha hb => Or.inl ?_⟩
    have da := ((ha.1 ea).2 ab).1
    refine ⟨by omega,?_,fun r => ?_⟩
    · by_cases eb : E b
      · have := ((hb.1 eb).1 rfl).2
        omega
      · exact (hb.2 eb).2.le
    · have := reach_pos sa.symm r.symm
      omega
  refine ⟨fun _ => False,fun A B s lf ds sa sb ha hb => ?_⟩
  have ka := ha.2 ea
  by_cases eb : E b
  · have db := ((hb.1 eb).2 id).1
    refine Or.inr ⟨by omega,ka.2.le,fun r => ?_⟩
    have := reach_pos sb.symm r.symm
    omega
  have kb := hb.2 eb
  by_cases ra : A.Reachable s a
  · exact Or.inr ⟨kb.1.le,ka.2.le,fun rb =>
      ab (ends lf.2 ds.le ka.1.le kb.1.le sa sb ra rb)⟩
  · exact Or.inl ⟨ka.1.le,kb.2.le,ra⟩

theorem restoreFirst {K A B : SimpleGraph V} {s a b x : V}
    (h : Dec K A B) (sa : s ≠ a) (sb : s ≠ b) (sx : s ≠ x) (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (na : ¬ K.Adj s a) (nb : ¬ K.Adj s b) (nx : ¬ K.Adj s x)
    (As : d A s = 1) (Bs : d B s = 0) (Ax : d A x = 1) (Bx : d B x = 0)
    (ch : (d A a ≤ 1 ∧ d B b ≤ 1 ∧ ¬ A.Reachable s a) ∨
      (d A b ≤ 1 ∧ d B a ≤ 1 ∧ ¬ A.Reachable s b)) :
    ∃ C D, Dec (K ⊔ edge s a ⊔ edge s b ⊔ edge s x) C D ∧ d C x = 1 ∧ d D x = 1 ∧
      ∀ v, v ≠ s → v ≠ a → v ≠ b → v ≠ x → d C v = d A v ∧ d D v = d B v := by
  have un : ∀ v, v ≠ x → ¬ B.Reachable v x := fun v ne r => by
    have := reach_pos ne.symm r.symm
    omega
  rcases ch with ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact serveFirst h sa sb sx ab ax bx na nb nx As Bs u v Ax Bx w (un b bx)
  · obtain ⟨C,D,p,d1,d2,k⟩ := serveFirst h sb sa sx ab.symm bx ax nb na nx As Bs u v Ax Bx w (un a ax)
    rw [sup_right_comm K (edge s b) (edge s a)] at p
    exact ⟨C,D,p,d1,d2,fun v vs va vb vx => k v vs vb va vx⟩

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → V → Prop} {H S T : V}

def cut (f : V → V → Prop) (s x r : V) := f x r ∧ r ≠ s

theorem cut_add {s a b c : V} (ga : G.Adj a s) (gb : G.Adj b s) (gc : G.Adj c s)
    (fib : ∀ x, f x s ↔ x = a ∨ x = b ∨ x = c) (ns : ∀ y, ¬ f s y) :
    J G f ⊔ edge s a ⊔ edge s b ⊔ edge s c = J G (cut f s) := by
  ext u v
  rw [sup_adj, sup_adj, sup_adj, edge_iff ga.ne.symm, edge_iff gb.ne.symm,
    edge_iff gc.ne.symm]
  change (((G.Adj u v ∧ ¬ f u v ∧ ¬ f v u) ∨ _) ∨ _) ∨ _ ↔
    G.Adj u v ∧ ¬ (f u v ∧ v ≠ s) ∧ ¬ (f v u ∧ u ≠ s)
  have k1 := fib u
  have k2 := fib v
  constructor
  · rintro (((⟨h1, h2, h3⟩ | h) | h) | h)
    · exact ⟨h1, fun k => h2 k.1, fun k => h3 k.1⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ga.symm, fun k => ns _ k.1, fun k => k.2 rfl⟩
      · exact ⟨ga, fun k => k.2 rfl, fun k => ns _ k.1⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨gb.symm, fun k => ns _ k.1, fun k => k.2 rfl⟩
      · exact ⟨gb, fun k => k.2 rfl, fun k => ns _ k.1⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨gc.symm, fun k => ns _ k.1, fun k => k.2 rfl⟩
      · exact ⟨gc, fun k => k.2 rfl, fun k => ns _ k.1⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases p : f u v
    · have e : v = s := by
        by_contra e
        exact h2 ⟨p, e⟩
      subst e
      rcases k1.1 p with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    by_cases q : f v u
    · have e : u = s := by
        by_contra e
        exact h3 ⟨q, e⟩
      subst e
      rcases k2.1 q with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl (Or.inl (Or.inl ⟨h1, p, q⟩))

theorem triple {x s : V} (a : f x s) (n : {y | f y s}.ncard = 3) :
    ∃ u v, u ≠ v ∧ u ≠ x ∧ v ≠ x ∧ f u s ∧ f v s ∧ ∀ w, f w s ↔ w = u ∨ w = v ∨ w = x := by
  have k := Set.ncard_sdiff_singleton_add_one (show x ∈ {y | f y s} from a) (Set.toFinite _)
  obtain ⟨u,v,uv,e⟩ := Set.ncard_eq_two.1
    (show ({y | f y s} \ {x}).ncard = 2 by omega)
  have m : ∀ w, f w s ∧ w ≠ x ↔ w = u ∨ w = v := fun w =>
    (show w ∈ {y | f y s} \ {x} ↔ w ∈ ({u,v} : Set V) by rw [e])
  have a1 := (m u).2 (Or.inl rfl)
  have a2 := (m v).2 (Or.inr rfl)
  refine ⟨u,v,uv,a1.2,a2.2,a1.1,a2.1,fun w => ?_⟩
  by_cases wx : w = x
  · subst w; simp [a]
  · have := m w; tauto

variable (c : Plan G H S T f)
include c

theorem Plan.cut_family (s : V) : Family G H (cut f s) := by
  refine ⟨fun x a => c.hf.2 x a.1,?_⟩
  rintro x u ⟨a,b⟩
  have e : {y | cut f s y u} = {y | f y u} := Set.ext fun y =>
    ⟨fun k => k.1,fun k => ⟨k,b⟩⟩
  rw [e]
  exact c.fam x u a

theorem Plan.cut_sep {s t x : V} (a : f x s) (b : f x t) (ne : s ≠ t) : Sep (cut f s) := by
  rintro y u v ⟨yu,us⟩ ⟨yv,vs⟩
  by_contra k
  have hs := (c.shared x s t a b ne).1
  have hu := (c.shared y u v yu yv k).1
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction

theorem Plan.other {s t x y : V} (a : f x s) (b : f x t) (ne : s ≠ t) (yx : y ≠ x)
    (ys : f y s) (u : V) (yu : f y u) : u = s := by
  by_contra k
  have hs := (c.shared x s t a b ne)
  have hy := (c.shared y u s yu ys k).1
  apply yx
  apply hs.2.1
  · rcases hy with ⟨e,_⟩ | ⟨_,e⟩
    · exact e ▸ yu
    · exact e ▸ ys
  · rcases hy with ⟨_,e⟩ | ⟨e,_⟩
    · exact e ▸ ys
    · exact e ▸ yu

theorem Plan.cut_deg {s x : V} (a : f x s) (v : V) (dv : d (J G (cut f s)) v ≤ 2) :
    v ≠ s ∧ (¬ f v s → d (J G (cut f s)) v = d (J G f) v) := by
  have vs : v ≠ s := by
    rintro rfl
    have ds := (c.fam _ _ a).2.1
    have eq : d (J G (cut f v)) v = d G v := d_congr fun y =>
      ⟨fun k => k.1,fun k => ⟨k,fun h => c.no ds y h.1,fun h => h.2 rfl⟩⟩
    omega
  refine ⟨vs,fun k => d_congr fun y => ?_⟩
  change G.Adj v y ∧ ¬ (f v y ∧ y ≠ s) ∧ ¬ (f y v ∧ v ≠ s) ↔ G.Adj v y ∧ ¬ f v y ∧ ¬ f y v
  by_cases e : y = s
  · subst y; tauto
  · tauto

theorem Plan.cut_leaf {s y : V} (ys : f y s) (un : ∀ v, f y v → v = s) :
    d (J G (cut f s)) y = 3 := by
  have dy := (c.fam _ _ ys).1
  rw [← dy]
  refine d_congr fun v => ⟨fun k => k.1,fun k => ⟨k,fun a => a.2 (un v a.1),fun b => ?_⟩⟩
  have := (c.fam _ _ b.1).2.1
  omega

end OMA.Ten.Stars

namespace OMA.Ten.Stars
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → V → Prop} {H S T : V}
variable (c : Plan G H S T f)
include c

theorem Plan.first {s t x : V} {E : V → Prop} {r : V → ℕ} (fl : Flexible (J G f) E r)
    (xs : f x s) (xt : f x t) (st : s ≠ t) (dx : d (J G f) x = 1)
    (rs : r s = 1) (rx : r x = 1) (ex : ¬ E x) :
    Flexible (J G (cut f s)) E r := by
  classical
  intro g
  have data := c.fam x s xs
  obtain ⟨a,b,ab,ax,bx,as',bs,fib⟩ := triple xs data.2.2.2
  have ua := c.other xs xt st ax as'
  have ub := c.other xs xt st bx bs
  have da := c.ordinary as' ua
  have db := c.ordinary bs ub
  have ga := (c.fam a s as').2.2.1
  have gb := (c.fam b s bs).2.2.1
  have gx := data.2.2.1
  obtain ⟨w,hw⟩ := firstWish E ab
  let req := fun v => if v = a ∨ v = b then w v else g v
  obtain ⟨A,B,D,fix,hit⟩ := fl req
  have ha : Hit E w A B a := by
    have k := hit a da
    simpa [Hit,req] using k
  have hb : Hit E w A B b := by
    have k := hit b db
    simpa [Hit,req] using k
  have As := (fix s (c.dJ_cen xs)).trans rs
  have Ax := (fix x dx).trans rx
  have Bs : d B s = 0 := by
    have := (D.d_add s).trans (c.dJ_cen xs)
    omega
  have Bx : d B x = 0 := by
    have := (D.d_add x).trans dx
    omega
  obtain ⟨C,L,R,cx,lx,same⟩ := restoreFirst D ga.ne.symm gb.ne.symm gx.ne.symm ab ax bx
    (fun k => k.2.2 as') (fun k => k.2.2 bs) (fun k => k.2.2 xs)
    As Bs Ax Bx (hw A B s D.1 As ga.ne.symm gb.ne.symm ha hb)
  rw [cut_add ga gb gx fib (c.no data.2.1)] at R
  have xx : d (J G (cut f s)) x = 2 := by rw [← R.d_add,cx,lx]
  have away : ∀ v, d (J G (cut f s)) v ≤ 2 → v ≠ x →
      d (J G (cut f s)) v = d (J G f) v ∧ d C v = d A v ∧ d L v = d B v ∧ req v = g v := by
    intro v dv vx
    have va : v ≠ a := fun e => by
      rw [e,c.cut_leaf as' ua] at dv
      omega
    have vb : v ≠ b := fun e => by
      rw [e,c.cut_leaf bs ub] at dv
      omega
    have cd := c.cut_deg xs v dv
    have nv : ¬ f v s := by rw [fib]; tauto
    have sv := same v cd.1 va vb vx
    exact ⟨cd.2 nv,sv.1,sv.2,if_neg (not_or.2 ⟨va,vb⟩)⟩
  refine ⟨C,L,R,?_,?_⟩
  · intro v dv
    obtain ⟨eq,k,_⟩ := away v (by omega) (fun e => by subst v; omega)
    exact k.trans (fix v (eq.symm.trans dv))
  · intro v dv
    by_cases vx : v = x
    · subst v
      exact ⟨fun e => absurd e ex,fun _ => ⟨cx,lx⟩⟩
    obtain ⟨eq,k,l,m⟩ := away v dv.le vx
    have j := hit v (eq.symm.trans dv)
    unfold Hit at j ⊢
    rw [m] at j
    rwa [k,l]

theorem Col.shared {A B : SimpleGraph V} (h : Col G f H S T A B)
    (acA : A.IsAcyclic) (acB : B.IsAcyclic) {x : V}
    (xs : f x S) (xt : f x T) (ax : d A x = 1) : ∃ C L, Dec G C L := by
  have fl := h.flex c acA acB
  have dx := c.double xs xt
  have ex : ¬ (d (J G f) x = 2 ∧ d A x ≠ d B x) := fun k => by have := k.1; omega
  by_cases a : d A S = 1
  · exact finish (c.cut_family S) (c.cut_sep xs xt c.ne) (c.first fl xs xt c.ne dx a ax ex)
  · have diff := h.diff c xs xt
    have := (h.par.d_add S).trans (c.dJ_cen xs)
    have := (h.par.d_add T).trans (c.dJ_cen xt)
    have b : d A T = 1 := by omega
    exact finish (c.cut_family T) (c.cut_sep xt xs c.ne.symm) (c.first fl xt xs c.ne.symm dx b ax ex)

theorem Plan.restore : ∃ A B, Dec G A B := by
  obtain ⟨A,B,h,acA,acB⟩ := Col.exists_acyclic c c.exists_col
  by_cases sep : Sep f
  · exact finish ⟨c.hf.2,c.fam⟩ sep (h.flex c acA acB)
  unfold Sep at sep
  push Not at sep
  obtain ⟨x,u,v,a,b,ne⟩ := sep
  have e : f x S ∧ f x T := by
    rcases (c.shared x u v a b ne).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  have := (h.par.d_add x).trans (c.double e.1 e.2)
  by_cases ax : d A x = 1
  · exact h.shared c acA acB e.1 e.2 ax
  · exact h.symm.shared c acB acA e.1 e.2 (by omega)

end OMA.Ten.Stars

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {z : V}

/-- Two linear forests suffice when all degrees are three or four and `Hub G z` holds. -/
theorem star_two (deg : ∀ v, d G v = 3 ∨ d G v = 4) (hub : Hub G z) : ∃ A B, Dec G A B := by
  rcases Stars.select deg hub with d | ⟨s,t,f,p⟩
  · exact d
  · exact p.restore

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V]

/-- Split a connected 10-regular graph by alternating along a closed trail. -/
theorem split10 (G : SimpleGraph V) (co : G.Connected) (reg : ∀ v, d G v = 10) :
    ∃ X Y, Par G X Y ∧ Almost X ∧ ∀ v, d Y v ≤ 5 := by
  classical
  obtain ⟨v⟩ := co.nonempty
  obtain ⟨w,a⟩ := exists_adj (show 1 ≤ d G v by rw [reg]; decide)
  obtain ⟨u,p,hp,_,all⟩ := long_trail G (fun x => by rw [reg]; decide) ⟨v,w,a⟩
  have mem : ∀ x, x ∈ p.support := fun x =>
    reach_closed (fun y => y ∈ p.support)
      (fun y z yz hy => p.snd_mem_support_of_mem_edges (all y hy z yz)) (co u x) p.start_mem_support
  have par : Par G (alt p).1 (alt p).2 := by
    refine ⟨alt_disj p hp,fun x y => ?_⟩
    rw [alt_adj]
    exact ⟨all x (mem x) y,fun h => p.adj_of_mem_edges h⟩
  have pair : ∀ x, (d (alt p).1 x = 5 ∧ d (alt p).2 x = 5) ∨
      (x = u ∧ d (alt p).1 x = 6 ∧ d (alt p).2 x = 4) := by
    intro x
    have total := (par.d_add x).trans (reg x)
    have bal := alt_count p hp x
    by_cases e : x = u
    · rw [if_pos e] at bal
      rcases Nat.even_or_odd p.length with ev | od
      · rw [ev.neg_one_pow] at bal
        omega
      · rw [od.neg_one_pow] at bal
        exact Or.inr ⟨e,by omega,by omega⟩
    · rw [if_neg e,zero_mul] at bal
      omega
  refine ⟨_,_,par,⟨fun x => ?_,fun x y _ dx dy => ?_⟩,fun x => ?_⟩
  · have := pair x; omega
  · have eq : ∀ v, d (alt p).1 v = 6 → v = u := by
      intro v k
      rcases pair v with a | a
      · omega
      · exact a.1
    exact (eq x dx).trans (eq y dy).symm
  · have := pair x; omega

theorem single {G : SimpleGraph V} (l : IsLinearForest G) : HasLinearForestDecomposition G 1 :=
  ⟨fun _ => G, fun _ => ⟨l,le_rfl⟩, fun _ _ =>
    ⟨fun a => ⟨0,a,fun _ _ => Subsingleton.elim _ _⟩,fun ⟨_,a,_⟩ => a⟩⟩

theorem Dec.two {G A B : SimpleGraph V} (D : Dec G A B) : HasLinearForestDecomposition G 2 := by
  refine ⟨![A, B], fun i => ?_, fun x y => ?_⟩
  · fin_cases i
    · exact ⟨D.1, fun x y h => (D.2.2.2 x y).2 (Or.inl h)⟩
    · exact ⟨D.2.1, fun x y h => (D.2.2.2 x y).2 (Or.inr h)⟩
  · rw [D.2.2.2 x y]
    constructor
    · rintro (h | h)
      · refine ⟨0, h, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd hi (D.2.2.1 x y h)
      · refine ⟨1, h, fun i hi => ?_⟩
        fin_cases i
        · exact absurd h (D.2.2.1 x y hi)
        · rfl
    · rintro ⟨i, hi, -⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi

theorem Par.forests {G H K : SimpleGraph V} {k l : ℕ} (h : Par G H K)
    (hH : HasLinearForestDecomposition H k) (hK : HasLinearForestDecomposition K l) :
    HasLinearForestDecomposition G (k + l) := by
  obtain ⟨C, hC, pC⟩ := hH
  obtain ⟨E, hE, pE⟩ := hK
  refine ⟨Fin.append C E, fun i => ?_, fun x y => ⟨fun a => ?_, ?_⟩⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨(hC i).1, (hC i).2.trans h.left⟩
    | right i =>
      rw [Fin.append_right]
      exact ⟨(hE i).1, (hE i).2.trans h.right⟩
  · rcases (h.2 x y).1 a with a | a
    · obtain ⟨i, hi, u⟩ := (pC x y).1 a
      refine ⟨Fin.castAdd l i, by simpa only [Fin.append_left] using hi, fun j hj => ?_⟩
      induction j using Fin.addCases with
      | left j => rw [u j (by simpa only [Fin.append_left] using hj)]
      | right j =>
        simp only [Fin.append_right] at hj
        exact absurd ((hE j).2 hj) (h.1 x y a)
    · obtain ⟨i, hi, u⟩ := (pE x y).1 a
      refine ⟨Fin.natAdd k i, by simpa only [Fin.append_right] using hi, fun j hj => ?_⟩
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at hj
        exact absurd a (h.1 x y ((hC j).2 hj))
      | right j => rw [u j (by simpa only [Fin.append_right] using hj)]
  · rintro ⟨j, hj, -⟩
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left] at hj
      exact h.left ((hC j).2 hj)
    | right j =>
      simp only [Fin.append_right] at hj
      exact h.right ((hE j).2 hj)

/-- Change one coordinate. -/
def flip {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool := Function.update x i (!x i)

theorem flip_flip {N : ℕ} (x : Fin N → Bool) (i : Fin N) : flip (flip x i) i = x := by
  simp [flip]

theorem flip_ne {N : ℕ} (x : Fin N → Bool) (i : Fin N) : flip x i ≠ x := fun h => by
  have := congrFun h i
  simp [flip] at this

theorem flip_inj {N : ℕ} (x : Fin N → Bool) : Function.Injective (flip x) := fun i j h => by
  by_contra ne
  have := congrFun h i
  simp [flip, Function.update_of_ne ne] at this

/-- From `N`-regular graphs to graphs with degrees at most `N`. -/
theorem lift (N k : ℕ)
    (reg : ∀ {W : Type} [Fintype W] (H : SimpleGraph W), (∀ w, d H w = N) →
      HasLinearForestDecomposition H k)
    (G : SimpleGraph V) (bound : ∀ v, d G v ≤ N) : HasLinearForestDecomposition G k := by
  classical
  let H : SimpleGraph (V × (Fin N → Bool)) :=
    { Adj := fun p q => (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ ∃ i : Fin N, i.val < N - d G p.1 ∧ q.2 = flip p.2 i)
      symm := ⟨fun p q h => by
        rcases h with ⟨e, a⟩ | ⟨e, i, hi, h⟩
        · exact Or.inl ⟨e.symm, a.symm⟩
        · exact Or.inr ⟨e.symm, i, e ▸ hi, by rw [h, flip_flip]⟩⟩
      loopless := ⟨fun p h => by
        rcases h with ⟨_, a⟩ | ⟨_, i, _, h⟩
        · exact G.loopless.irrefl _ a
        · exact flip_ne _ _ h.symm⟩ }
  have regular : ∀ p, d H p = N := by
    rintro ⟨v, x⟩
    let base := fun u : V => (u, x)
    let col := fun i : Fin (N - d G v) => (v, flip x (Fin.castLE (Nat.sub_le _ _) i))
    have ib : Function.Injective base := fun _ _ h => congrArg Prod.fst h
    have ic : Function.Injective col := fun _ _ h =>
      Fin.castLE_injective _ (flip_inj x (congrArg Prod.snd h))
    have e : H.neighborSet (v, x) = base '' G.neighborSet v ∪ col '' Set.univ := by
      ext ⟨u, y⟩
      constructor
      · rintro (⟨e, a⟩ | ⟨e, i, hi, h⟩)
        · exact Or.inl ⟨u, a, Prod.ext rfl e⟩
        · exact Or.inr ⟨⟨i.val, hi⟩, trivial, Prod.ext e h.symm⟩
      · rintro (⟨w, hw, h⟩ | ⟨i, -, h⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inl ⟨rfl, hw⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr ⟨rfl, _, i.isLt, rfl⟩
    have dis : Disjoint (base '' G.neighborSet v) (col '' Set.univ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨i, -, h⟩
      exact G.ne_of_adj hu (congrArg Prod.fst h)
    unfold d
    rw [e, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ ib, Set.ncard_image_of_injective _ ic, Set.ncard_univ,
      Nat.card_fin]
    exact Nat.add_sub_of_le (bound v)
  obtain ⟨D, hD, part⟩ := reg H regular
  let f := fun v : V => (v, fun _ : Fin N => false)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have layer (u v : V) : H.Adj (f u) (f v) ↔ G.Adj u v := by
    constructor
    · rintro (h | ⟨-, i, -, h⟩)
      · exact h.2
      · exact absurd h.symm (flip_ne _ _)
    · exact fun h => Or.inl ⟨rfl, h⟩
  refine ⟨fun i => (D i).comap f, fun i => ⟨⟨?_, fun v => ?_⟩, fun u v uv => ?_⟩, fun u v => ?_⟩
  · exact SimpleGraph.IsAcyclic.comap (⟨f, fun h => h⟩ : (D i).comap f →g D i) inj (hD i).1.1
  · have sub : f '' ((D i).comap f).neighborSet v ⊆ (D i).neighborSet (f v) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    rw [← Set.ncard_image_of_injective _ inj]
    exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((hD i).1.2 _)
  · exact (layer u v).1 ((hD i).2 uv)
  · rw [← layer u v, part (f u) (f v)]
    rfl

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem induced_d {U : Set V} (cl : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ U) (x : U) :
    d (G.induce U) x = d G x.val := by
  have eq : Subtype.val '' ((G.induce U).neighborSet x) = G.neighborSet x.val := by
    ext y
    constructor
    · rintro ⟨w,a,rfl⟩
      exact a
    · intro a
      exact ⟨⟨y,cl _ x.property y a⟩,a,rfl⟩
  unfold d
  rw [← eq,Set.ncard_image_of_injective _ Subtype.val_injective]

theorem local_acyclic {F : SimpleGraph V} (sub : F ≤ G)
    (ok : ∀ C : G.ConnectedComponent, (F.induce C.supp).IsAcyclic) : F.IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y a
  let C := G.connectedComponentMk x
  have hx : x ∈ C.supp := rfl
  have hy := C.mem_supp_of_adj_mem_supp hx (sub a)
  let u : C.supp := ⟨x,hx⟩
  let v : C.supp := ⟨y,hy⟩
  have uv : (F.induce C.supp).Adj u v := a
  have br := isAcyclic_iff_forall_adj_isBridge.1 (ok C) uv
  rw [isBridge_iff] at br ⊢
  intro r
  let K := (F.induce C.supp).deleteEdges {s(u,v)}
  let P : V → Prop := fun z => ∃ hz : z ∈ C.supp, K.Reachable u ⟨z,hz⟩
  have step : ∀ z w, (F.deleteEdges {s(x,y)}).Adj z w → P z → P w := by
    rintro z w e ⟨hz,k⟩
    rw [deleteEdges_adj] at e
    have hw := C.mem_supp_of_adj_mem_supp hz (sub e.1)
    have b : K.Adj ⟨z,hz⟩ ⟨w,hw⟩ := by
      rw [deleteEdges_adj]
      refine ⟨e.1,fun m => e.2 ?_⟩
      rw [Set.mem_singleton_iff] at m ⊢
      exact congrArg (Sym2.map (Subtype.val : C.supp → V)) m
    exact ⟨hw,k.trans b.reachable⟩
  obtain ⟨_,p⟩ := reach_closed P step r ⟨hx,Reachable.refl u⟩
  exact br p

def combine (G : SimpleGraph V) (F : ∀ C : G.ConnectedComponent, SimpleGraph C.supp) :
    SimpleGraph V where
  Adj x y := ∃ (C : G.ConnectedComponent) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
    (F C).Adj ⟨x,hx⟩ ⟨y,hy⟩
  symm := ⟨fun _ _ ⟨C,hx,hy,a⟩ => ⟨C,hy,hx,a.symm⟩⟩
  loopless := ⟨fun _ ⟨_,_,_,a⟩ => a.ne rfl⟩

theorem combined (F : ∀ C : G.ConnectedComponent, SimpleGraph C.supp)
    (C : G.ConnectedComponent) : (combine G F).induce C.supp = F C := by
  ext x y
  constructor
  · rintro ⟨D,hx,hy,a⟩
    obtain rfl := ConnectedComponent.eq_of_common_vertex x.property hx
    exact a
  · exact fun a => ⟨C,x.property,y.property,a⟩

/-- Combine decompositions of the connected components using the same `k` indices. -/
theorem components (P : ∀ {W : Type} [Fintype W], SimpleGraph W → Prop) (k : ℕ)
    (inheritP : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (S : Set W) [Fintype S],
      (∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) → P H → P (H.induce S))
    (solve : ∀ {W : Type} [Fintype W] (H : SimpleGraph W), H.Connected → P H →
      HasLinearForestDecomposition H k) (p : P G) : HasLinearForestDecomposition G k := by
  classical
  have each : ∀ C : G.ConnectedComponent, HasLinearForestDecomposition (G.induce C.supp) k :=
    fun C => solve _ C.connected_toSimpleGraph
      (inheritP G C.supp (fun _ hx _ a => C.mem_supp_of_adj_mem_supp hx a) p)
  unfold HasLinearForestDecomposition at each
  choose F l part using each
  let D := fun i => combine G (fun C => F C i)
  have sub : ∀ i, D i ≤ G := by
    rintro i x y ⟨C,hx,hy,a⟩
    exact (l C i).2 a
  have eq : ∀ i (C : G.ConnectedComponent), (D i).induce C.supp = F C i :=
    fun i C => combined (fun C => F C i) C
  refine ⟨D,fun i => ⟨⟨?_,?_⟩,sub i⟩,fun x y => ?_⟩
  · apply local_acyclic (sub i)
    intro C
    rw [eq]
    exact (l C i).1.1
  · intro x
    let C := G.connectedComponentMk x
    let u : C.supp := ⟨x,rfl⟩
    have e := induced_d (G := D i) (U := C.supp)
      (fun _ hx _ a => C.mem_supp_of_adj_mem_supp hx (sub i a)) u
    rw [eq] at e
    change d (D i) u.val ≤ 2
    rw [← e]
    exact (l C i).1.2 u
  · constructor
    · intro a
      let C := G.connectedComponentMk x
      let u : C.supp := ⟨x,rfl⟩
      let v : C.supp := ⟨y,C.mem_supp_of_adj_mem_supp u.property a⟩
      have e : ∀ i, (D i).Adj x y ↔ (F C i).Adj u v := by
        intro i
        rw [← eq]
        rfl
      obtain ⟨i,hi,un⟩ := (part C u v).1 a
      exact ⟨i,(e i).2 hi,fun j hj => un j ((e j).1 hj)⟩
    · rintro ⟨i,hi,_⟩
      exact sub i hi

end OMA.Ten

namespace OMA.Ten
open LinearArboricityConjecture SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem threeConn (co : G.Connected) (a : Almost G) : HasLinearForestDecomposition G 3 := by
  by_cases e : ∃ z, d G z = 6
  · obtain ⟨z,hz⟩ := e
    have n : Near G z := ⟨hz, fun v ne => (a.1 v).resolve_right fun h => ne (a.2 v z (co v z) h hz)⟩
    obtain ⟨F,H,p,l,deg,h,hub⟩ := internal co n
    obtain ⟨_,_,q⟩ := star_two deg hub
    exact p.forests (single l) q.two
  · exact five_regular G fun v => (a.1 v).resolve_right fun h => e ⟨v,h⟩

theorem three (a : Almost G) : HasLinearForestDecomposition G 3 := by
  refine components (fun H => Almost H) 3 ?_ (fun _ => threeConn) a
  intro W _ H S _ cl h
  constructor
  · intro v
    rw [induced_d cl]
    exact h.1 v.val
  · intro x y r dx dy
    rw [induced_d cl] at dx dy
    exact Subtype.ext (h.2 _ _ (r.map (Embedding.induce S).toHom) dx dy)

theorem tenConn (G : SimpleGraph V) (co : G.Connected) (reg : ∀ v, d G v = 10) :
    HasLinearForestDecomposition G 6 := by
  obtain ⟨X,Y,p,a,b⟩ := split10 G co reg
  exact p.forests (three a) (lift 5 3 (fun H => five_regular H) Y b)

theorem six_forests : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard = 10) → HasLinearForestDecomposition G 6 := by
  intro V _ G reg
  refine components (fun H => ∀ v, d H v = 10) 6 ?_ tenConn reg
  intro W _ H S _ cl h v
  exact (induced_d cl v).trans (h v.val)

end OMA.Ten

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro W _ _ G reg
  exact OMA.Ten.six_forests G reg
