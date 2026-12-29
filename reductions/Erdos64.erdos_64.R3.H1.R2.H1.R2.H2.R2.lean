import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R2

-- Credit: @Rahpaka
-- Source: https://www.erdosproblems.com/64

/-!
Contract the components of the subgraph T of triangle edges.
In the absence of a power-of-two cycle, each component is induced and
there is at most one edge between two components. For the second claim,
suppose two different edges cross the same cut between components.
If the internal distances sum to d, their two internal paths can be
lengthened independently, realizing all cycle lengths from d+2 to 2d+2.
This interval contains a power of two whenever d is positive.

The remaining cases distinguish a matching of external edges from a
two-edge path through three different components.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H2_R2

open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2
  (joinTerminalPaths noDyadic_commonNeighbor_unique)

private theorem hitPower (n : ℕ) (hn : 3 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ n ≤ 2 ^ k ∧ 2 ^ k + 2 ≤ 2 * n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · obtain ⟨k, hk, lo, hi⟩ := ih h
      by_cases e : n + 1 ≤ 2 ^ k
      · exact ⟨k, hk, e, by omega⟩
      · refine ⟨k + 1, by omega, ?_, ?_⟩ <;> rw [pow_succ] <;> omega
    · exact ⟨2, le_rfl, by norm_num; omega, by norm_num; omega⟩

-- The private path expansion lemma is reproduced from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos64.erdos_64.R3.H1.R2.H1.R2.lean#L24
-- Original contribution: https://github.com/lefttosolve2/open-math-agents/pull/155108
private theorem expandShortest {U : Type*} {K : SimpleGraph U}
    (unique : ∀ {a b x y : U}, a ≠ b → K.Adj a x → K.Adj b x →
      K.Adj a y → K.Adj b y → x = y) :
    ∀ {u v : U} (p : K.Walk u v), p.length = K.dist u v →
      (∀ a b, s(a,b) ∈ p.edges → ∃ x, K.Adj a x ∧ K.Adj b x) →
      ∀ j : ℕ, j ≤ p.length →
        ∃ q : K.Walk u v, q.IsPath ∧ q.length = p.length + j ∧
          ∀ x ∈ q.support, K.dist x v ≤ p.length ∧
            (K.dist x v = p.length → x = u ∨
              ∃ y, K.Adj u x ∧ K.Adj u y ∧ K.Adj x y ∧ K.dist y v < p.length) := by
  intro u v p
  induction p with
  | nil =>
    intro _ _ j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    refine ⟨.nil, Walk.IsPath.nil, by simp, ?_⟩
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst x
    simp
  | @cons a b v ab p ih =>
    intro shortest triangles j hj
    simp only [Walk.length_cons] at hj
    have headDist : K.dist a v = p.length + 1 := by
      simpa only [Walk.length_cons] using shortest.symm
    have tailShortest : p.length = K.dist b v := by
      obtain ⟨r, hr⟩ := p.reachable.exists_walk_length_eq_dist
      have upper := SimpleGraph.dist_le p
      have lower := SimpleGraph.dist_le (r.cons ab)
      simp only [Walk.length_cons, hr] at lower
      omega
    have tailTriangles (x y : U) (he : s(x,y) ∈ p.edges) :
        ∃ t, K.Adj x t ∧ K.Adj y t :=
      triangles x y (by
        simp only [Walk.edges_cons, List.mem_cons]
        exact Or.inr he)
    by_cases hj' : j ≤ p.length
    · obtain ⟨q, hq, qlen, bound⟩ := ih tailShortest tailTriangles j hj'
      have fresh : a ∉ q.support := by
        intro ha
        have h := (bound a ha).1
        omega
      refine ⟨q.cons ab, hq.cons fresh, by simp only [Walk.length_cons, qlen]; omega, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with h | ht
      · subst t
        exact ⟨by omega, fun _ => Or.inl rfl⟩
      · have h := (bound t ht).1
        exact ⟨by omega, fun e => by omega⟩
    · obtain ⟨x, ax, bx⟩ := triangles a b (by simp)
      have hj'' : j - 1 ≤ p.length := by omega
      obtain ⟨q, hq, qlen, bound⟩ := ih tailShortest tailTriangles (j - 1) hj''
      have upper : K.dist x v ≤ p.length + 1 := by
        simpa only [Walk.length_cons] using SimpleGraph.dist_le (p.cons bx.symm)
      have lower : p.length ≤ K.dist x v := by
        obtain ⟨r, hr⟩ := (p.cons bx.symm).reachable.exists_walk_length_eq_dist
        have step := SimpleGraph.dist_le (r.cons ax)
        simp only [Walk.length_cons, hr] at step
        omega
      have freshX : x ∉ q.support := by
        intro hx
        obtain ⟨h, eqCase⟩ := bound x hx
        rcases eqCase (by omega) with e | ⟨y, _, by', xy, dy⟩
        · exact bx.ne e.symm
        · have e : a = y := unique bx.ne ab.symm ax.symm by' xy
          rw [← e, headDist] at dy
          omega
      have freshA : a ∉ (q.cons bx.symm).support := by
        simp only [Walk.support_cons, List.mem_cons, not_or]
        refine ⟨ax.ne, ?_⟩
        intro ha
        have h := (bound a ha).1
        omega
      refine ⟨.cons ax (.cons bx.symm q), (hq.cons freshX).cons freshA,
        by simp only [Walk.length_cons, qlen]; omega, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with h | h | ht
      · subst t
        exact ⟨by omega, fun _ => Or.inl rfl⟩
      · subst t
        exact ⟨by omega, fun _ =>
          Or.inr ⟨b, ax, ab, bx.symm, by rw [← tailShortest]; omega⟩⟩
      · have h := (bound t ht).1
        exact ⟨by omega, fun e => by omega⟩

variable {V : Type} {G T : SimpleGraph V}

/-- All lengths from the internal distance to twice that distance are attained
inside a component, including the zero-length case. -/
theorem internalLengths
    (tri : ∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ c, G.Adj a c ∧ G.Adj b c)
    (uniqueG : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y)
    {u v : V} (h : T.Reachable u v) (j : ℕ) (hj : j ≤ T.dist u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = T.dist u v + j ∧
      ∀ z ∈ p.support, T.Reachable u z := by
  classical
  have sub : T ≤ G := fun {a b} e => ((tri a b).mp e).1
  have unique {a b x y : V} (ne : a ≠ b) (ax : T.Adj a x) (bx : T.Adj b x)
      (ay : T.Adj a y) (by' : T.Adj b y) : x = y :=
    uniqueG ne (sub ax) (sub bx) (sub ay) (sub by')
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
  have allTri (a b : V) (e : s(a,b) ∈ q.edges) : ∃ c, T.Adj a c ∧ T.Adj b c := by
    obtain ⟨ab, c, ac, bc⟩ := (tri a b).mp (q.adj_of_mem_edges e)
    exact ⟨c, (tri a c).mpr ⟨ac, b, ab, bc.symm⟩,
      (tri b c).mpr ⟨bc, a, ab.symm, ac.symm⟩⟩
  obtain ⟨p, hp, len, _⟩ := expandShortest unique q hq allTri j (by omega)
  let f : T →g G := ⟨id, fun e => sub e⟩
  refine ⟨p.map f, hp.map (f := f) (fun _ _ e => e), ?_, ?_⟩
  · rw [Walk.length_map, len, hq]
  · intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact (p.takeUntil w hw).reachable

/-- There are no missing internal edges in the subgraph of triangle edges. -/
theorem inducedTriangle
    (tri : ∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ c, G.Adj a c ∧ G.Adj b c)
    (avoid : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {u v : V} (h : T.Reachable u v) (e : G.Adj u v) : T.Adj u v := by
  by_contra no
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
  have nz : q.length ≠ 0 := fun eq => e.ne (Walk.eq_of_length_eq_zero eq)
  have ne : q.length ≠ 1 := fun eq => no (Walk.adj_of_length_eq_one eq)
  obtain ⟨k, hk, lo, hi⟩ := hitPower (T.dist u v + 1) (by omega)
  obtain ⟨p, hp, len, _⟩ :=
    internalLengths tri (noDyadic_commonNeighbor_unique avoid) h (2 ^ k - (T.dist u v + 1)) (by omega)
  have edgeLen := e.length_toWalk
  have overlap : ∀ z, z ∈ p.support → z ∈ e.toWalk.support → z = u ∨ z = v := by
    intro z _ hz
    simpa [e.support_toWalk] using hz
  obtain ⟨c, hc, clen⟩ := joinTerminalPaths p e.toWalk hp e.isPath_toWalk overlap (by omega)
  exact avoid ⟨k, u, c, hk, hc, by omega⟩

/-- Parallel links between triangle components realize an interval of lengths.
We orient them so the two endpoints on the first side are distinct. The
endpoints on the other side may coincide. Only uniqueness of common neighbours
is needed here, so the construction also applies in graphs with longer cycles. -/
theorem twoLinkInterval
    (tri : ∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ c, G.Adj a c ∧ G.Adj b c)
    (uniqueG : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → x = y)
    {a b x y : V} (ab : G.Adj a b) (xy : G.Adj x y)
    (ax : T.Reachable a x) (by' : T.Reachable b y) (sep : ¬ T.Reachable a b)
    (ne : a ≠ x) (n : ℕ) (lo : T.dist a x + T.dist b y + 2 ≤ n)
    (hi : n ≤ 2 * (T.dist a x + T.dist b y) + 2) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = n := by
  let t := n - (T.dist a x + T.dist b y + 2)
  let i := min t (T.dist a x)
  obtain ⟨p, hp, lp, cp⟩ := internalLengths tri uniqueG ax i (min_le_right _ _)
  have bound : t - i ≤ T.dist b y := by unfold i t; omega
  obtain ⟨q, hq, lq, cq⟩ := internalLengths tri uniqueG by' (t - i) bound
  have disjoint (z : V) (hz : T.Reachable a z) (mem : z ∈ q.support) : False :=
    sep (hz.trans (cq z mem).symm)
  have endFresh : x ∉ q.support := disjoint x ax
  have startFresh : a ∉ (q.concat xy.symm).support := by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact fun h => h.elim (disjoint a .rfl) ne
  let r : G.Walk a x := .cons ab (q.concat xy.symm)
  have hr : r.IsPath := (hq.concat endFresh xy.symm).cons startFresh
  have overlap : ∀ z, z ∈ p.support → z ∈ r.support → z = a ∨ z = x := by
    intro z zp zr
    simp only [r, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at zr
    rcases zr with h | h | h
    · exact Or.inl h
    · exact (disjoint z (cp z zp) h).elim
    · exact Or.inr h
  have pos : 0 < T.dist a x := by
    obtain ⟨s, hs⟩ := ax.exists_walk_length_eq_dist
    have h : s.length ≠ 0 := fun e => ne (Walk.eq_of_length_eq_zero e)
    omega
  have len : p.length + r.length = n := by
    simp only [r, Walk.length_cons, Walk.length_concat, lp, lq, i, t]
    omega
  obtain ⟨c, hc, length⟩ := joinTerminalPaths p r hp hr overlap (by omega)
  exact ⟨c, hc, length.trans len⟩

/-- Thus the graph obtained by contracting triangle components has no
parallel edges, even when the proposed links share an endpoint. -/
theorem singleLink
    (tri : ∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ c, G.Adj a c ∧ G.Adj b c)
    (avoid : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b x y : V} (ab : G.Adj a b) (xy : G.Adj x y)
    (ax : T.Reachable a x) (by' : T.Reachable b y) (sep : ¬ T.Reachable a b) :
    a = x ∧ b = y := by
  have first {a b x y : V} (ab : G.Adj a b) (xy : G.Adj x y)
      (ax : T.Reachable a x) (by' : T.Reachable b y) (sep : ¬ T.Reachable a b) : a = x := by
    by_contra ne
    obtain ⟨p, len⟩ := ax.exists_walk_length_eq_dist
    have pos : p.length ≠ 0 := fun e => ne (Walk.eq_of_length_eq_zero e)
    obtain ⟨k, hk, lo, hi⟩ := hitPower (T.dist a x + T.dist b y + 2) (by omega)
    obtain ⟨c, hc, eq⟩ := twoLinkInterval tri (noDyadic_commonNeighbor_unique avoid)
      ab xy ax by' sep ne (2 ^ k) lo (by omega)
    exact avoid ⟨k, a, c, hk, hc, eq⟩
  exact ⟨first ab xy ax by' sep, first ab.symm xy.symm by' ax (fun h => sep h.symm)⟩

/-- The edges outside triangles form a matching. Every vertex lies in a triangle. -/
def H1 : Prop :=
  ∀ (V : Type) (G T : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (a b : {x : V // x ≠ z}),
      (G.induce {x : V | x ≠ z}).Reachable a b) →
    (∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ x, G.Adj a x ∧ G.Adj b x) →
    (∃ a b, T.Adj a b) →
    (∃ a b, G.Adj a b ∧ ¬ T.Adj a b) →
    (∀ (z : V) (a b : {x : V // x ≠ z}), T.Adj z a → T.Adj z b → a ≠ b →
      (T.induce {x : V | x ≠ z}).Reachable a b → T.Adj a b) →
    (∀ a b, G.Adj a b → ¬ T.Adj a b → ∃ (k : ℕ) (p : G.Walk a b),
      2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ a b (k : ℕ), G.Adj a b → 1 ≤ k → ∀ (p q : G.Walk a b),
      p.IsPath → q.IsPath → p.length = 2 ^ k → q.length = 2 ^ k →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ a b, T.Reachable a b → G.Adj a b → T.Adj a b) →
    (∀ a b x y, G.Adj a b → G.Adj x y → T.Reachable a x → T.Reachable b y →
      ¬ T.Reachable a b → a = x ∧ b = y) →
    (∀ z x y, G.Adj z x → ¬ T.Adj z x → G.Adj z y → ¬ T.Adj z y → x = y) →
    (∀ z, ∃ x, T.Adj z x) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Two edges share a vertex and run through three distinct components of T. -/
def H2 : Prop :=
  ∀ (V : Type) (G T : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (a b : {x : V // x ≠ z}),
      (G.induce {x : V | x ≠ z}).Reachable a b) →
    (∀ a b, T.Adj a b ↔ G.Adj a b ∧ ∃ x, G.Adj a x ∧ G.Adj b x) →
    (∃ a b, T.Adj a b) →
    (∃ a b, G.Adj a b ∧ ¬ T.Adj a b) →
    (∀ (z : V) (a b : {x : V // x ≠ z}), T.Adj z a → T.Adj z b → a ≠ b →
      (T.induce {x : V | x ≠ z}).Reachable a b → T.Adj a b) →
    (∀ a b, G.Adj a b → ¬ T.Adj a b → ∃ (k : ℕ) (p : G.Walk a b),
      2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ a b (k : ℕ), G.Adj a b → 1 ≤ k → ∀ (p q : G.Walk a b),
      p.IsPath → q.IsPath → p.length = 2 ^ k → q.length = 2 ^ k →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ≠ a ∧ x ≠ b) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ a b, T.Reachable a b → G.Adj a b → T.Adj a b) →
    (∀ a b x y, G.Adj a b → G.Adj x y → T.Reachable a x → T.Reachable b y →
      ¬ T.Reachable a b → a = x ∧ b = y) →
    (∃ z x y, G.Adj z x ∧ G.Adj z y ∧ ¬ T.Reachable z x ∧ ¬ T.Reachable z y ∧
      ¬ T.Reachable x y) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 V G T _ _ degree connected tri someT someOther blocks routes overlap
  classical
  by_contra avoid
  have uniq : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y :=
    fun _ _ _ _ => noDyadic_commonNeighbor_unique avoid
  have inside : ∀ a b, T.Reachable a b → G.Adj a b → T.Adj a b :=
    fun _ _ => inducedTriangle tri avoid
  have links : ∀ a b x y, G.Adj a b → G.Adj x y → T.Reachable a x → T.Reachable b y →
      ¬ T.Reachable a b → a = x ∧ b = y := fun _ _ _ _ => singleLink tri avoid
  by_cases matching : ∀ z x y, G.Adj z x → ¬ T.Adj z x → G.Adj z y → ¬ T.Adj z y → x = y
  · have covered (z : V) : ∃ x, T.Adj z x := by
      have two : 1 < (G.neighborFinset z).card := by
        rw [card_neighborFinset_eq_degree]
        exact (by decide : 1 < 3).trans_le (degree.trans (G.minDegree_le_degree z))
      obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp two
      by_contra none
      exact ne (matching z x y ((G.mem_neighborFinset z x).mp hx) (fun e => none ⟨x, e⟩)
        ((G.mem_neighborFinset z y).mp hy) (fun e => none ⟨y, e⟩))
    exact avoid (h1 V G T degree connected tri someT someOther blocks routes overlap
      uniq inside links matching covered)
  · push Not at matching
    obtain ⟨z, x, y, zx, nx, zy, ny, ne⟩ := matching
    have sx : ¬ T.Reachable z x := fun r => nx (inside z x r zx)
    have sy : ¬ T.Reachable z y := fun r => ny (inside z y r zy)
    have sxy : ¬ T.Reachable x y := fun r => ne (links z x z y zx zy .rfl r sx).2
    exact avoid (h2 V G T degree connected tri someT someOther blocks routes overlap
      uniq inside links ⟨z, x, y, zx, zy, sx, sy, sxy⟩)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H2_R2
