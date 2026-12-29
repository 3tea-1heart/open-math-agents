import OMAReductions.R_mo_282017_R1_H3_R1

-- Reduction mo-282017.R1.H3.R1.H1.R2 of the lower inequality in Conjecture 3
-- Credit: @winsid96

/-!
Put A = R(r,s−1), B = R(r−1,s−1) and N = A+B. We need a graph on N
vertices with no r-clique or s-stable set. H1 asks for N−1 vertices.
H2 concerns only the resulting family of graphs if nonempty.

For one more vertex, its neighbours must meet every (s−1)-stable set and
contain no (r−1)-clique. One can minimise the neighbourhood until every
neighbour has a private stable set. At this particular order, at least B
neighbours are necessary, forcing an (s−1)-stable set among them.

The two hypotheses are necessary as well as sufficient. Independently,
the proposed inequality would give a binomial lower bound starting at
any column t ≥ 3 and R(d+4,d+3) ≥ (d+8) 2^d − 1.
-/

namespace OMA.R_mo_282017_R1_H3_R1_H1_R2

open OMA.S_mo_282017 SimpleGraph

/-- The non-strict inequality asks only for the graph on N−1 vertices. -/
def H1 : Prop :=
  ∀ r s n : ℕ, s < r → 3 < s → (n : ℤ) + 1 = R r (s - 1) + R (r - 1) (s - 1) →
    ∃ G : SimpleGraph (Fin n), G.CliqueFree r ∧ Gᶜ.CliqueFree s

/-- Whenever that family is nonempty, some member has an inclusion-minimal
transversal of the (s−1)-stable sets containing no (r−1)-clique. The size,
private witnesses and internal stable set restrict the search. -/
def H2 : Prop :=
  ∀ r s n : ℕ, s < r → 3 < s → (n : ℤ) + 1 = R r (s - 1) + R (r - 1) (s - 1) →
    (∃ G : SimpleGraph (Fin n), G.CliqueFree r ∧ Gᶜ.CliqueFree s) →
    ∃ (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
      G.CliqueFree r ∧ Gᶜ.CliqueFree s ∧
      (∀ t, G.IsNClique (r - 1) t → ¬ t ⊆ T) ∧
      (∀ t, Gᶜ.IsNClique (s - 1) t → ¬ Disjoint t T) ∧
      (∀ x ∈ T, ∃ t, Gᶜ.IsNClique (s - 1) t ∧ Disjoint t (T.erase x)) ∧
      R (r - 1) (s - 1) ≤ (T.card : ℤ) ∧
      ∃ t, Gᶜ.IsNClique (s - 1) t ∧ t ⊆ T

section

-- The following Ramsey lemmas are adapted to the argument order of Arrows.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/proofs/mo-220910.lean#L7-L91 (via LTS Wiki)
lemma liftClique {α β : Type} {k : ℕ} {H : SimpleGraph α} {G : SimpleGraph β}
    (f : α ↪ β) (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    {S : Finset α} (hS : H.IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨?_, (Finset.card_map f).trans hS.card_eq⟩
  intro x hx y hy hxy
  change x ∈ S.map f at hx
  change y ∈ S.map f at hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hf a b (hS.isClique ha hb (fun e => hxy (congrArg f e)))

-- Restrict to an embedded set of vertices. A blue clique there would lift to one in Gᶜ.
lemma redInside {m n s t : ℕ} (h : Arrows s t m) (G : SimpleGraph (Fin n))
    (f : Fin m ↪ Fin n) (hb : Gᶜ.CliqueFree t) :
    ∃ S : Finset (Fin m), G.IsNClique s (S.map f) := by
  rcases h (G.comap f) with ⟨S, hS⟩ | ⟨S, hS⟩
  · exact ⟨S, liftClique (H := G.comap f) (G := G) f (fun _ _ e => e) hS⟩
  · exfalso
    refine hb (S.map f) (liftClique (H := (G.comap f)ᶜ) (G := Gᶜ) f ?_ hS)
    intro a b e
    obtain ⟨hne, hnot⟩ := ((G.comap f).compl_adj a b).mp e
    exact (G.compl_adj (f a) (f b)).mpr ⟨fun eq => hne (f.injective eq), hnot⟩

lemma arrowsOfContradiction {n s t : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree s → Gᶜ.CliqueFree t → False) :
    Arrows s t n := by
  intro G
  by_contra bad
  exact h G (fun S hS => bad (Or.inl ⟨S, hS⟩)) (fun S hS => bad (Or.inr ⟨S, hS⟩))

lemma swapColors {n s t : ℕ} (h : Arrows s t n) : Arrows t s n := by
  intro G
  have hg := h Gᶜ
  rw [compl_compl] at hg
  exact hg.symm

lemma two (n : ℕ) : Arrows 2 n n := by
  intro G
  by_cases h : ∃ a b, G.Adj a b
  · obtain ⟨a, b, e⟩ := h
    have hb : G.IsNClique 1 {b} := SimpleGraph.isNClique_singleton.mpr rfl
    left
    refine ⟨insert a {b}, hb.insert ?_⟩
    intro c hc
    have eq : c = b := Finset.mem_singleton.mp hc
    subst c
    exact e
  · right
    refine ⟨Finset.univ, ?_, Finset.card_fin n⟩
    intro a _ b _ hab
    exact (G.compl_adj a b).mpr ⟨hab, fun e => h ⟨a, b, e⟩⟩

lemma degreeBound {m n s t : ℕ} (h : Arrows s t m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.CliqueFree (s + 1)) (hb : Gᶜ.CliqueFree t) (v : Fin n) :
    G.degree v < m := by
  by_contra hbad
  have hcard : Fintype.card (Fin m) ≤ (G.neighborFinset v).card := by
    rw [Fintype.card_fin, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  obtain ⟨S, hS⟩ := redInside h G f hb
  refine hr (insert v (S.map f)) (hS.insert ?_)
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  exact (G.mem_neighborFinset v (f a)).mp (hf ⟨a, rfl⟩)

lemma degreeBounds {p q n s t : ℕ} (hp : Arrows s (t + 1) p) (hq : Arrows t (s + 1) q)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.CliqueFree (s + 1)) (hb : Gᶜ.CliqueFree (t + 1)) (v : Fin n) :
    G.degree v < p ∧ n - 1 - G.degree v < q := by
  have hrr : (Gᶜ)ᶜ.CliqueFree (s + 1) := by
    rw [compl_compl]
    exact hr
  have hblue := degreeBound hq Gᶜ hb hrr v
  rw [G.degree_compl v, Fintype.card_fin] at hblue
  exact ⟨degreeBound hp G hr hb v, hblue⟩

lemma step {p q n s t : ℕ} (hp : Arrows s (t + 1) p) (hq : Arrows t (s + 1) q)
    (hn : p + q ≤ n) (hn0 : 0 < n) : Arrows (s + 1) (t + 1) n := by
  classical
  apply arrowsOfContradiction
  intro G hr hb
  obtain ⟨h₁, h₂⟩ := degreeBounds hp hq G hr hb ⟨0, hn0⟩
  omega

theorem finite_ramsey {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : ∃ n, Arrows r s n := by
  induction r, hr using Nat.le_induction generalizing s with
  | base => exact ⟨s, two s⟩
  | succ r hr ih =>
    induction s, hs using Nat.le_induction with
    | base => exact ⟨r + 1, swapColors (two _)⟩
    | succ s hs jh =>
      obtain ⟨p, hp⟩ := ih (show 2 ≤ s + 1 by omega)
      obtain ⟨q, hq⟩ := jh
      exact ⟨p + q + 1, step hp (swapColors hq) (by omega) (by omega)⟩

end

section

/-- Restriction along any embedding preserves both prohibitions. -/
lemma restrict {α β : Type} {G : SimpleGraph β} {r s : ℕ}
    (f : α ↪ β) (hr : G.CliqueFree r) (hs : Gᶜ.CliqueFree s) :
    (G.comap f).CliqueFree r ∧ (G.comap f)ᶜ.CliqueFree s := by
  constructor
  · exact fun t ht => hr (t.map f) (liftClique (G := G) f (fun _ _ e => e) ht)
  · intro t ht
    apply hs (t.map f)
    refine liftClique f ?_ ht
    intro a b h
    obtain ⟨hne, hnot⟩ := ((G.comap f).compl_adj a b).mp h
    exact (G.compl_adj _ _).mpr ⟨fun eq => hne (f.injective eq), hnot⟩

theorem below_iff {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (V : Type) [Fintype V] :
    (Fintype.card V : ℤ) < R r s ↔
      ∃ G : SimpleGraph V, G.CliqueFree r ∧ Gᶜ.CliqueFree s := by
  let P := {n : ℕ | Arrows r s n}
  have hp : P.Nonempty := finite_ramsey hr hs
  change (Fintype.card V : ℤ) < (↑(sInf P) : ℤ) ↔ _
  rw [Nat.cast_lt]
  constructor
  · intro h
    by_contra hnone
    apply h.not_ge
    apply Nat.sInf_le
    apply arrowsOfContradiction
    intro G ha hb
    exact hnone ⟨_, restrict (Fintype.equivFin V).toEmbedding ha hb⟩
  · rintro ⟨G, ha, hb⟩
    by_contra! h
    let f : Fin (sInf P) ↪ V :=
      (Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding
    obtain ⟨hc, hd⟩ := restrict f ha hb
    have hm : Arrows r s (sInf P) := Nat.sInf_mem hp
    rcases hm (G.comap f) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hc t ht
    · exact hd t ht

theorem below_fin {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (n : ℕ) :
    (n : ℤ) < R r s ↔ ∃ G : SimpleGraph (Fin n), G.CliqueFree r ∧ Gᶜ.CliqueFree s := by
  simpa only [Fintype.card_fin] using below_iff hr hs (Fin n)

theorem left_le_R {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : (r : ℤ) ≤ R r s := by
  have hx : ((r - 1 : ℕ) : ℤ) < R r s := by
    apply (below_fin hr hs _).mpr
    refine ⟨⊤, cliqueFree_of_card_lt (by simp; omega), ?_⟩
    rw [compl_top]
    exact cliqueFree_bot hs
  omega

end

section

open Finset

/-- Read a graph on Option V as a graph and a distinguished neighbourhood. -/
theorem cliqueFree_option {V : Type} {G : SimpleGraph V}
    {F : SimpleGraph (Option V)} (hG : ∀ a b, F.Adj (some a) (some b) ↔ G.Adj a b)
    (k : ℕ) :
    F.CliqueFree (k + 1) ↔ G.CliqueFree (k + 1) ∧
      ∀ t, G.IsNClique k t → ¬ ∀ a ∈ t, F.Adj none (some a) := by
  classical
  have lift {j : ℕ} {t : Finset V} (ht : G.IsNClique j t) :
      F.IsNClique j (t.map Function.Embedding.some) :=
    liftClique _ (fun x y h => (hG x y).mpr h) ht
  constructor
  · intro free
    refine ⟨fun t ht => free _ (lift ht), ?_⟩
    intro t ht adj
    apply free _ ((lift ht).insert (a := none) ?_)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact adj a ha
  · rintro ⟨old, miss⟩ t ht
    have hcl : G.IsClique (t.eraseNone : Set V) := by
      intro a ha b hb hab
      exact (hG a b).mp (ht.isClique (mem_eraseNone.mp ha) (mem_eraseNone.mp hb)
        (fun e => hab (Option.some.inj e)))
    by_cases hn : none ∈ t
    · apply miss t.eraseNone ⟨hcl, by rw [card_eraseNone_of_mem hn, ht.card_eq]; omega⟩
      intro a ha
      exact ht.isClique hn (mem_eraseNone.mp ha) (by simp)
    · exact old _ ⟨hcl, by rw [card_eraseNone_of_not_mem hn, ht.card_eq]⟩

lemma extend_graph {V : Type} (G : SimpleGraph V) (T : Finset V) :
    ∃ F : SimpleGraph (Option V), (∀ x y, F.Adj (some x) (some y) ↔ G.Adj x y) ∧
      ∀ x, F.Adj none (some x) ↔ x ∈ T := by
  let e : Option V → Option V → Prop
    | none, none => False
    | none, some y => y ∈ T
    | some x, none => x ∈ T
    | some x, some y => G.Adj x y
  have hsym : Std.Symm e := by
    constructor
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact (show G.Adj a b from h).symm
  have hirr : Std.Irrefl e := by
    constructor
    rintro (_ | a)
    · exact id
    · exact G.loopless.irrefl a
  exact ⟨⟨e, hsym, hirr⟩, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

end

section

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0544cdb7c3c10532412c982c964015c50fb00e1/reductions/RamseyNumbers.ramsey_number_three_eight.R1.H2.R1.lean#L38-L50 (via LTS Wiki)
lemma minimal_hits {V : Type} [DecidableEq V] (k : ℕ) (G : SimpleGraph V) (T : Finset V)
    (hit : ∀ S : Finset V, Gᶜ.IsNClique k S → ¬Disjoint S T) :
    ∃ B⊆T, (∀ S : Finset V, Gᶜ.IsNClique k S → ¬Disjoint S B) ∧
      ∀ x∈B, ∃ S : Finset V, Gᶜ.IsNClique k S ∧ Disjoint S (B.erase x) := by
  classical
  let p (B : Finset V) := ∀ S : Finset V, Gᶜ.IsNClique k S → ¬Disjoint S B
  let U := T.powerset.filter p
  have hU : T ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (by rfl), hit⟩
  obtain ⟨B, hb, minimal⟩ := exists_min_image U Finset.card ⟨T, hU⟩
  obtain ⟨hbt, hm⟩ := mem_filter.mp hb
  have hs := mem_powerset.mp hbt
  refine ⟨B, hs, hm, ?_⟩
  intro x hx
  by_contra! fail
  have smaller : p (B.erase x) := fail
  have lt : (B.erase x).card < B.card := card_erase_lt_of_mem hx
  exact lt.not_ge (minimal _ (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) hs), smaller⟩))

theorem extension_iff {V : Type} {G : SimpleGraph V} {F : SimpleGraph (Option V)}
    {T : Finset V} (hG : ∀ x y, F.Adj (some x) (some y) ↔ G.Adj x y)
    (hT : ∀ x, F.Adj none (some x) ↔ x ∈ T) (r s : ℕ) :
    F.CliqueFree (r + 1) ∧ Fᶜ.CliqueFree (s + 1) ↔
    G.CliqueFree (r + 1) ∧ Gᶜ.CliqueFree (s + 1) ∧
      (∀ t, G.IsNClique r t → ¬ t ⊆ T) ∧
      ∀ t, Gᶜ.IsNClique s t → ¬ Disjoint t T := by
  have hG' : ∀ x y, Fᶜ.Adj (some x) (some y) ↔ Gᶜ.Adj x y := by
    intro x y
    simp [compl_adj, hG]
  have hT' (x : V) : Fᶜ.Adj none (some x) ↔ x ∉ T := by
    simp [compl_adj, hT]
  rw [cliqueFree_option hG r, cliqueFree_option hG' s]
  simp only [hT, hT', Finset.subset_iff, Finset.disjoint_left]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

end

section

open Finset

theorem small_subset {V : Type} {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (G : SimpleGraph V) (T : Finset V)
    (red : ∀ t, G.IsNClique r t → ¬ t ⊆ T)
    (blue : ∀ t, Gᶜ.IsNClique s t → ¬ t ⊆ T) : (T.card : ℤ) < R r s := by
  let e : ↥T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have sub (u : Finset ↥T) : u.map e ⊆ T := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact a.property
  rw [← Fintype.card_coe T]
  apply (below_iff hr hs ↥T).mpr
  refine ⟨G.comap e, ?_, ?_⟩
  · exact fun u h => red _ (liftClique (G := G) e (fun _ _ h => h) h) (sub u)
  · intro u hu
    refine blue _ (liftClique (G := Gᶜ) e ?_ hu) (sub u)
    intro a b h
    obtain ⟨hne, hnot⟩ := ((G.comap e).compl_adj a b).mp h
    exact (G.compl_adj _ _).mpr ⟨fun eq => hne (e.injective eq), hnot⟩

/-- A transversal at the proposed order must itself contain a stable set
of size s−1, provided it contains no (r−1)-clique. -/
theorem large_hits {r s n : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hn : (n : ℤ) + 1 = R r (s - 1) + R (r - 1) (s - 1))
    (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (free : G.CliqueFree r)
    (red : ∀ t, G.IsNClique (r - 1) t → ¬ t ⊆ T)
    (hit : ∀ t, Gᶜ.IsNClique (s - 1) t → ¬ Disjoint t T) :
    R (r - 1) (s - 1) ≤ (T.card : ℤ) ∧
      ∃ t, Gᶜ.IsNClique (s - 1) t ∧ t ⊆ T := by
  have hu : ((Tᶜ : Finset (Fin n)).card : ℤ) < R r (s - 1) := by
    apply small_subset (by omega) (by omega) G
    · exact fun t ht _ => free t ht
    · intro t ht hsub
      exact hit t ht (disjoint_left.mpr fun _ ha => mem_compl.mp (hsub ha))
  rw [card_compl, Fintype.card_fin] at hu
  have hsize : R (r - 1) (s - 1) ≤ (T.card : ℤ) := by omega
  refine ⟨hsize, ?_⟩
  by_contra! bad
  exact hsize.not_gt (small_subset (by omega) (by omega) G T red bad)

end

section

theorem last_vertex {r s n : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hn : (n : ℤ) + 1 = R r (s - 1) + R (r - 1) (s - 1)) :
    (n : ℤ) + 1 < R r s ↔
    ∃ (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
      G.CliqueFree r ∧ Gᶜ.CliqueFree s ∧
      (∀ t, G.IsNClique (r - 1) t → ¬ t ⊆ T) ∧
      (∀ t, Gᶜ.IsNClique (s - 1) t → ¬ Disjoint t T) ∧
      (∀ x ∈ T, ∃ t, Gᶜ.IsNClique (s - 1) t ∧ Disjoint t (T.erase x)) ∧
      R (r - 1) (s - 1) ≤ (T.card : ℤ) ∧
      ∃ t, Gᶜ.IsNClique (s - 1) t ∧ t ⊆ T := by
  have h := below_iff (r := r) (s := s) (by omega) (by omega) (Option (Fin n))
  rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  rw [h]
  have er : r - 1 + 1 = r := by omega
  have es : s - 1 + 1 = s := by omega
  constructor
  · rintro ⟨F, ha, hb⟩
    classical
    let G := F.comap (some : Fin n → Option (Fin n))
    let U := Finset.univ.filter fun x => F.Adj none (some x)
    have hu : ∀ x, F.Adj none (some x) ↔ x ∈ U := by simp [U]
    have e := extension_iff (G := G) (F := F) (fun _ _ => Iff.rfl) hu (r-1) (s-1)
    rw [er, es] at e
    obtain ⟨ga, gb, red, hit⟩ := e.mp ⟨ha, hb⟩
    obtain ⟨T, sub, ht, hw⟩ := minimal_hits _ G U hit
    have no : ∀ t, G.IsNClique (r - 1) t → ¬ t ⊆ T :=
      fun t hcl hsub => red t hcl (Finset.Subset.trans hsub sub)
    exact ⟨G, T, ga, gb, no, ht, hw, large_hits hr hs hn G T ga no ht⟩
  · rintro ⟨G, T, ga, gb, red, hit, _⟩
    obtain ⟨F, hg, ht⟩ := extend_graph G T
    have e := extension_iff hg ht (r-1) (s-1)
    rw [er, es] at e
    exact ⟨F, e.mpr ⟨ga, gb, red, hit⟩⟩

open Finset

/-- Partition the vertices into s−1 disjoint cliques of size r−1. -/
theorem product_bound {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((r : ℤ) - 1) * ((s : ℤ) - 1) + 1 ≤ R r s := by
  let V := Fin (r - 1) × Fin (s - 1)
  let G : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ x.2 = y.2
      symm := ⟨fun x y h => ⟨Ne.symm h.1, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have red : G.CliqueFree r := by
    intro t ht
    have inj : Set.InjOn Prod.fst (t : Set V) := by
      intro a ha b hb he
      by_contra hne
      exact hne (Prod.ext he (ht.isClique ha hb hne).2)
    have h := card_le_univ (t.image Prod.fst)
    rw [card_image_iff.mpr inj, ht.card_eq, Fintype.card_fin] at h
    omega
  have blue : Gᶜ.CliqueFree s := by
    intro t ht
    have inj : Set.InjOn Prod.snd (t : Set V) := by
      intro a ha b hb he
      by_contra hne
      exact ((G.compl_adj a b).mp (ht.isClique ha hb hne)).2 ⟨hne, he⟩
    have h := card_le_univ (t.image Prod.snd)
    rw [card_image_iff.mpr inj, ht.card_eq, Fintype.card_fin] at h
    omega
  have h := (below_iff hr hs V).mpr ⟨G, red, blue⟩
  simp only [V, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at h
  omega

/-- Iterating the proposed increment down to column 3. -/
theorem growth (h : OMA.R_mo_282017_R1_H3_R1.H1) (d r : ℕ) (hl : 3 + d < r) :
    (2 : ℤ) ^ d * (2 * r - d) ≤ R r (3 + d) + 1 := by
  induction d generalizing r with
  | zero =>
    have hb := product_bound (r := r) (s := 3) (by omega) (by decide)
    norm_num at hb ⊢
    linarith
  | succ d ih =>
    have h₁ := ih r (by omega)
    have h₂ := ih (r-1) (by omega)
    have h₃ := h r (3 + (d+1)) hl (by omega)
    rw [show 3 + (d+1) - 1 = 3 + d by omega] at h₃
    have h₄ : R r (3+d) + 1 + (R (r-1) (3+d) + 1) ≤ R r (3+(d+1)) + 1 := by omega
    rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one] at h₂
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem near_diagonal (h : OMA.R_mo_282017_R1_H3_R1.H1) (d : ℕ) :
    (2 : ℤ) ^ d * (d + 8) ≤ R (d + 4) (d + 3) + 1 := by
  have h₁ := growth h d (d + 4) (by omega)
  rw [show 3+d = d+3 by omega] at h₁
  push_cast at h₁
  linarith

end

section

open Finset

/-- One binomial averaging step, including the two endpoints. -/
lemma pascal (f : ℕ → ℤ) (d : ℕ) :
    ∑ i ∈ range (d+2), ((d+1).choose i : ℤ) * f i =
      ∑ i ∈ range (d+1), (d.choose i : ℤ) * f i +
      ∑ i ∈ range (d+1), (d.choose i : ℤ) * f (i+1) := by
  have e : ∑ i ∈ range (d+1), (d.choose (i+1) : ℤ) * f (i+1) +
      (d.choose 0 : ℤ) * f 0 = ∑ i ∈ range (d+1), (d.choose i : ℤ) * f i := by
    rw [← sum_range_succ' (fun i => (d.choose i : ℤ) * f i) (d+1), sum_range_succ]
    simp
  rw [sum_range_succ' (fun i => ((d+1).choose i : ℤ) * f i) (d+1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul] at e ⊢
  linarith

/-- The lower bound can also start at any previously bounded column. -/
theorem binomial_bound (h : OMA.R_mo_282017_R1_H3_R1.H1) (t d r : ℕ)
    (ht : 3 ≤ t) (hr : t + d < r) :
    ∑ i ∈ range (d+1), (d.choose i : ℤ) * (R (r-i) t + 1) ≤ R r (t+d) + 1 := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    have h₁ := ih r (by omega)
    have h₂ := ih (r-1) (by omega)
    have h₃ := h r (t+(d+1)) hr (by omega)
    rw [show t + (d+1) - 1 = t + d by omega] at h₃
    rw [pascal (fun i => R (r-i) t + 1) d]
    have he (i : ℕ) : r - (i + 1) = r - 1 - i := by omega
    have shift :
        (∑ i ∈ range (d+1), (d.choose i : ℤ) * (R (r-(i+1)) t + 1)) ≤
          R (r-1) (t+d) + 1 := by
      apply le_trans _ h₂
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      rw [he i]
    exact (add_le_add h₁ shift).trans (by omega)

end

theorem converse (h : OMA.R_mo_282017_R1_H3_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro r s n hsr hs hn
    apply (below_fin (by omega) (by omega) n).mp
    have := h r s hsr hs
    omega
  · intro r s n hsr hs hn _
    apply (last_vertex (by omega) (by omega) hn).mp
    have := h r s hsr hs
    omega

theorem main : H1 → H2 → OMA.R_mo_282017_R1_H3_R1.H1 := by
  intro h₁ h₂ r s hsr hs
  have hA := left_le_R (r := r) (s := s-1) (by omega) (by omega)
  have hB := left_le_R (r := r-1) (s := s-1) (by omega) (by omega)
  let n := (R r (s - 1) + R (r - 1) (s - 1) - 1).toNat
  have hn : (n : ℤ) + 1 = R r (s - 1) + R (r - 1) (s - 1) := by dsimp [n]; omega
  have good := h₁ r s n hsr hs hn
  have hlt := (last_vertex (by omega) (by omega) hn).mpr (h₂ r s n hsr hs hn good)
  omega

end OMA.R_mo_282017_R1_H3_R1_H1_R2
