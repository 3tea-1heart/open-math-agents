import OMAStatements.S_chemical_graph_minimum_wiener_index_four_regular

/-!
# An exact distance test for inserting one or two vertices into an edge

For two deficient vertices u,v, possibly equal, replace xy with xu,vy.
The central step already exists or has length zero. Only the two rows
at u,v are needed in addition to distances avoiding xy. This is the
edge-split approach discussed by brownjasonlee on the problem board.
The argument below uses Lipschitz potentials in both directions.
-/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R2

open SimpleGraph Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.lean (via LTS Wiki)
private theorem degree_sup_edge_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (a b x : Fin n) (hab : a ≠ b) :
    (G ⊔ edge a b).degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  by_cases ha : x = a
  · subst x
    have he : (edge a b).neighborFinset a = {b} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab, eq_comm]; aesop
    rw [he, if_pos (Or.inl rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  by_cases hb : x = b
  · subst x
    have he : (edge a b).neighborFinset b = {a} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab.symm, eq_comm]; aesop
    rw [he, if_pos (Or.inr rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  · have he : (edge a b).neighborFinset x = ∅ := by
      ext y
      simp [mem_neighborFinset, edge_adj, ha, hb]
    simp [he, ha, hb]

private theorem sum_gap_at {α : Type} [Fintype α] (f g : α → ℕ) (x : α)
    (h : ∀ y, f y ≤ g y) (hx : f x + 1 ≤ g x) :
    (∑ y, f y) + 1 ≤ ∑ y, g y := by
  have hrest : (∑ y ∈ Finset.univ.erase x, f y) ≤
      ∑ y ∈ Finset.univ.erase x, g y := Finset.sum_le_sum fun y _ => h y
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  have hg := Finset.sum_erase_add Finset.univ g (Finset.mem_univ x)
  omega

private theorem wiener_strict_sup_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (a b : Fin n) (hab : a ≠ b) (hna : ¬G.Adj a b) :
    wiener (G ⊔ edge a b) < wiener G := by
  let H := G ⊔ edge a b
  have hle : G ≤ H := le_sup_left
  have hdist : ∀ u v, H.dist u v ≤ G.dist u v :=
    fun u v => (hconn u v).dist_anti hle
  have hd : H.dist a b + 1 ≤ G.dist a b := by
    have hha : H.Adj a b := Or.inr <| (edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
    rw [dist_eq_one_iff_adj.mpr hha]
    exact hconn.one_lt_dist_of_ne_of_not_adj hab hna
  have hdb : H.dist b a + 1 ≤ G.dist b a := by
    rw [SimpleGraph.dist_comm (G:=H) (u:=b) (v:=a), SimpleGraph.dist_comm (G:=G) (u:=b) (v:=a)]
    exact hd
  let f : Fin n → ℕ := fun u => ∑ v, H.dist u v
  let g : Fin n → ℕ := fun u => ∑ v, G.dist u v
  have hrow : ∀ u, f u ≤ g u := fun u => Finset.sum_le_sum fun v _ => hdist u v
  have ha : f a + 1 ≤ g a := sum_gap_at _ _ b (hdist a) hd
  have hb : f b + 1 ≤ g b := sum_gap_at _ _ a (hdist b) hdb
  have hrows : ∀ u, f u + (if u = a ∨ u = b then 1 else 0) ≤ g u := by
    intro u
    split_ifs with hu
    · rcases hu with rfl|rfl <;> assumption
    · simpa using hrow u
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun u _ => hrows u
  rw [Finset.sum_add_distrib] at hs
  have hcount : (∑ u : Fin n, if u = a ∨ u = b then (1:ℕ) else 0) = 2 := by
    have h : (Finset.univ.filter fun u : Fin n => u = a ∨ u = b) = {a,b} := by
      ext u; simp
    rw [← Finset.sum_filter, h]
    simp [hab]
  rw [hcount] at hs
  change (∑ u, f u) / 2 < (∑ u, g u) / 2
  omega

private theorem deficient_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : Chemical G) (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (a b : Fin n) (ha : G.degree a < 4) (hb : G.degree b < 4) (hab : a ≠ b) :
    G.Adj a b := by
  by_contra hna
  let H := G ⊔ edge a b
  have hH : Chemical H := by
    refine ⟨hc.1.mono le_sup_left, ?_⟩
    intro x
    have h : H.degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
      unfold H
      convert degree_sup_edge_bound G a b x hab using 1
    have hdegree : H.degree x ≤ 4 := by
      split_ifs at h with hx
      · rcases hx with rfl | rfl <;> omega
      · have hm := hc.2 x
        omega
    convert hdegree using 1
    exact congrArg (fun i : Fintype (H.neighborSet x) => @SimpleGraph.degree _ H x i)
      (Subsingleton.elim _ _)
  exact (not_lt_of_ge (hmin H hH)) (wiener_strict_sup_edge G hc.1 a b hab hna)


variable {n : ℕ} {G H : SimpleGraph (Fin n)} {u v x y : Fin n}

private lemma cut_degree (hxy : G.Adj x y) (a : Fin n) :
    (G \ edge x y).degree a + (if a = x ∨ a = y then 1 else 0) ≤ G.degree a := by
  let B := G \ edge x y
  have sub : B.neighborFinset a ⊆ G.neighborFinset a := by
    intro b hb
    exact (G.mem_neighborFinset a b).mpr ((B.mem_neighborFinset a b).mp hb).1
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  split
  · next ha =>
      obtain ⟨b,hb,hcut⟩ : ∃ b, G.Adj a b ∧ (edge x y).Adj a b := by
        rcases ha with rfl | rfl
        · exact ⟨y,hxy,(edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩, hxy.ne⟩⟩
        · exact ⟨x,hxy.symm,(edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩, hxy.ne.symm⟩⟩
      apply Finset.card_lt_card
      exact ⟨sub, fun rev => ((B.mem_neighborFinset a b).mp
        (rev ((G.mem_neighborFinset a b).mpr hb))).2 hcut⟩
  · exact Finset.card_le_card sub

private lemma allowed (hc : Chemical G) (hxy : G.Adj x y)
    (hu : G.degree u < 4) (hv : G.degree v < 4) (huv : u = v → G.degree u ≤ 2)
    (hux : u ≠ x) (hvy : v ≠ y) (hH : H = G \ edge x y ⊔ edge u x ⊔ edge v y)
    (a : Fin n) : H.degree a ≤ 4 := by
  have unique (K : SimpleGraph (Fin n)) (i j : Fintype (K.neighborSet a)) :
      @SimpleGraph.degree _ K a i = @SimpleGraph.degree _ K a j :=
    congrArg (fun t => @SimpleGraph.degree _ K a t) (Subsingleton.elim _ _)
  let B := G \ edge x y
  let C := B ⊔ edge u x
  have h : B.degree a + (if a = x ∨ a = y then 1 else 0) ≤ G.degree a := by
    convert cut_degree hxy a using 1
  have h₁ : C.degree a ≤ B.degree a + (if a = u ∨ a = x then 1 else 0) := by
    convert degree_sup_edge_bound B u x a hux using 1
    · apply unique C
    · exact congrArg (fun t => t + if a = u ∨ a = x then 1 else 0) (unique B _ _)
  have h₂ : H.degree a ≤ C.degree a + (if a = v ∨ a = y then 1 else 0) := by
    rw [hH]
    convert degree_sup_edge_bound C v y a hvy using 1
    · apply unique (C ⊔ edge v y)
    · exact congrArg (fun t => t + if a = v ∨ a = y then 1 else 0) (unique C _ _)
  have hne := hxy.ne
  have h₃ := hc.2 a
  by_cases ha : a = u
  · subst a
    by_cases he : u = v
    · have h₄ := huv he
      split_ifs at * <;> grind
    · split_ifs at * <;> grind
  · by_cases hb : a = v
    · subst a
      split_ifs at * <;> grind
    · split_ifs at * <;> grind

/-- Distances from one endpoint of the central edge. Along the old graph
this row is still 1-Lipschitz, even on the removed edge. -/
private lemma port_row (hc : G.Connected) (hh : H.Connected)
    (hr : ∀ a b, G.Adj a b → H.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hs : ∀ a b, H.Adj a b → G.Adj a b ∨
      (a = u ∧ b = x) ∨ (a = x ∧ b = u) ∨ (a = v ∧ b = y) ∨ (a = y ∧ b = v))
    (hux : H.Adj u x) (hvy : H.Adj v y)
    (h : H.dist u v = G.dist u v) (hk : G.dist u v ≤ 1) (t : Fin n) :
    H.dist u t = min (G.dist u t) (min (1 + G.dist x t) (G.dist u v + 1 + G.dist y t)) := by
  have hx := dist_eq_one_iff_adj.mpr hux
  have hy := dist_eq_one_iff_adj.mpr hvy
  have h₂ : H.dist u y ≤ H.dist u v + H.dist v y := hh.dist_triangle
  have up (a b : Fin n) (hab : G.Adj a b) : H.dist u b ≤ H.dist u a + 1 := by
    rcases hr a b hab with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hh.dist_triangle (v := a)).trans (by rw [dist_eq_one_iff_adj.mpr e])
    · omega
    · omega
  have through (a b : Fin n) (p : G.Walk a b) : H.dist u b ≤ H.dist u a + p.length := by
    induction p with
    | nil => exact le_rfl
    | @cons a c b he p ih =>
      rw [Walk.length_cons]
      have := up a c he
      omega
  have upper (a : Fin n) : H.dist u t ≤ H.dist u a + G.dist a t := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a t
    rw [← hp]
    exact through _ _ p
  let f (z : Fin n) := min (G.dist u z) (min (1 + G.dist x z) (G.dist u v + 1 + G.dist y z))
  have step (a b : Fin n) (hab : H.Adj a b) : f b ≤ f a + 1 := by
    dsimp [f]
    rcases hs a b hab with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have tri (z : Fin n) : G.dist z b ≤ G.dist z a + 1 :=
        (hc.dist_triangle (v := a)).trans (by rw [dist_eq_one_iff_adj.mpr e])
      have := tri u
      have tx := tri x
      have ty := tri y
      omega
    all_goals simp only [dist_self]; omega
  have lower (a b : Fin n) (p : H.Walk a b) : f b ≤ f a + p.length := by
    induction p with
    | nil => exact le_rfl
    | @cons a c b he p ih =>
      rw [Walk.length_cons]
      have := step a c he
      omega
  apply le_antisymm
  · have a := upper u
    rw [dist_self] at a
    have b := upper x
    have c := upper y
    omega
  · obtain ⟨p,hp⟩ := hh.exists_walk_length_eq_dist u t
    have hz : f u = 0 := by simp [f]
    have := lower u t p
    rw [hz, zero_add,hp] at this
    exact this


/-- A shortest route either uses only the surviving edges, or meets
one of u and v. The separate reachability test matters for bridges. -/
private lemma avoid_or_visit (B : SimpleGraph (Fin n)) (hh : H.Connected)
    (sub : B ≤ H)
    (step : ∀ a b, H.Adj a b → B.Adj a b ∨ a = u ∨ a = v ∨ b = u ∨ b = v)
    (s t : Fin n) :
    let via := min (H.dist u s + H.dist u t) (H.dist v s + H.dist v t)
    H.dist s t = if B.Reachable s t then min (B.dist s t) via else via := by
  intro via
  have visit (a b : Fin n) (p : H.Walk a b) :
      (∃ q : B.Walk a b, q.length = p.length) ∨
      H.dist u a + H.dist u b ≤ p.length ∨ H.dist v a + H.dist v b ≤ p.length := by
    induction p with
    | nil => exact .inl ⟨.nil, rfl⟩
    | @cons a c b he p ih =>
      rw [Walk.length_cons]
      have move (z : Fin n) : H.dist z a ≤ H.dist z c + 1 :=
        (hh.dist_triangle (v := c)).trans (by rw [dist_eq_one_iff_adj.mpr he.symm])
      rcases ih with ⟨q,hq⟩ | hu | hv
      · rcases step a c he with h | rfl | rfl | rfl | rfl
        · exact .inl ⟨.cons h q, by rw [Walk.length_cons, hq]⟩
        · right; left
          rw [dist_self,zero_add]
          simpa only [Walk.length_cons] using dist_le (Walk.cons he p)
        · right; right
          rw [dist_self,zero_add]
          simpa only [Walk.length_cons] using dist_le (Walk.cons he p)
        · right; left
          rw [dist_eq_one_iff_adj.mpr he.symm,add_comm]
          exact Nat.add_le_add_right (dist_le p) _
        · right; right
          rw [dist_eq_one_iff_adj.mpr he.symm,add_comm]
          exact Nat.add_le_add_right (dist_le p) _
      · right; left; have := move u; omega
      · right; right; have := move v; omega
  have upper (z : Fin n) : H.dist s t ≤ H.dist z s + H.dist z t := by
    rw [SimpleGraph.dist_comm (G := H) (u := z) (v := s)]
    exact hh.dist_triangle
  have hvia : H.dist s t ≤ via := le_min (upper u) (upper v)
  apply le_antisymm
  · split
    · next hs => exact le_min (hs.dist_anti sub) hvia
    · exact hvia
  · obtain ⟨p,hp⟩ := hh.exists_walk_length_eq_dist s t
    rw [← hp]
    rcases visit s t p with ⟨q,hq⟩ | hu | hv
    · rw [if_pos q.reachable]
      exact min_le_of_left_le ((dist_le q).trans_eq hq)
    · have h : via ≤ p.length := min_le_of_left_le hu
      split
      · exact min_le_of_right_le h
      · exact h
    · have h : via ≤ p.length := min_le_of_right_le hv
      split
      · exact min_le_of_right_le h
      · exact h


/-- If all geodesics use the deleted edge, some orientation of that
edge splits a geodesic into two old shortest paths. -/
private lemma forced_crossing (hc : G.Connected) {s t : Fin n}
    (p : G.Walk s t) :
    (∃ q : (G \ edge x y).Walk s t, q.length = p.length) ∨
    G.dist x s + 1 + G.dist y t ≤ p.length ∨
    G.dist y s + 1 + G.dist x t ≤ p.length := by
  induction p with
  | nil => exact .inl ⟨.nil, rfl⟩
  | @cons a c b he p ih =>
    rw [Walk.length_cons]
    have move (z : Fin n) : G.dist z a ≤ G.dist z c + 1 :=
      (hc.dist_triangle (v := c)).trans (by rw [dist_eq_one_iff_adj.mpr he.symm])
    by_cases cut : (edge x y).Adj a c
    · have hp := dist_le p
      rcases ((edge_adj ..).mp cut).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · right; left; rw [dist_self]; omega
      · right; right; rw [dist_self]; omega
    rcases ih with ⟨q,hq⟩ | h | h
    · exact .inl ⟨.cons ⟨he,cut⟩ q, by rw [Walk.length_cons,hq]⟩
    · right; left; have := move x; omega
    · right; right; have := move y; omega

/-- Only two lengths need testing. For a single port the second test
can be omitted, since the total possible increase is one. -/
private lemma account (hc : G.Connected) (hk : G.dist u v ≤ 1) (s t : Fin n)
    (m : ℕ)
    (h₁ : m ≤ 1 + G.dist x s + (G.dist u v + 1 + G.dist y t))
    (h₂ : m ≤ G.dist u v + 1 + G.dist y s + (1 + G.dist x t)) :
    let B := G \ edge x y
    let d := G.dist s t
    let survives := fun i => ∃ p : B.Walk s t, p.length = d + i
    (if B.Reachable s t then min (B.dist s t) m else m) + (d - m) =
      d + (if survives 0 then 0 else
        min (m - d) (if survives 1 then 1 else 1 + G.dist u v)) := by
  intro B d survives
  have cap (no : ¬ survives 0) : m ≤ d + 1 + G.dist u v := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist s t
    have ep : p.length = d := hp
    rcases forced_crossing (x := x) (y := y) hc p with ⟨q,hq⟩ | h | h
    · exact (no ⟨q,hq.trans ep⟩).elim
    · omega
    · omega
  by_cases r : B.Reachable s t
  · rw [if_pos r]
    have lo : d ≤ B.dist s t := r.dist_anti sdiff_le
    obtain ⟨p,hp⟩ := r.exists_walk_length_eq_dist
    by_cases z : survives 0
    · rw [if_pos z]
      obtain ⟨q,hq⟩ := z
      have := dist_le q
      omega
    rw [if_neg z]
    have h := cap z
    have lt : d < B.dist s t := lt_of_le_of_ne lo fun e => z ⟨p,hp.trans e.symm⟩
    by_cases o : survives 1
    · rw [if_pos o]
      obtain ⟨q,hq⟩ := o
      have := dist_le q
      omega
    rw [if_neg o]
    have ne : B.dist s t ≠ d + 1 := fun e => o ⟨p,hp.trans e⟩
    omega
  · have no (i : ℕ) : ¬ survives i := fun ⟨p,_⟩ => r p.reachable
    rw [if_neg r, if_neg (no 0), if_neg (no 1)]
    have := cap (no 0)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean (via LTS Wiki)
open Finset in
private lemma twice_wiener (G : SimpleGraph (Fin n)) :
    2 * wiener G = ∑ s, ∑ t, G.dist s t := by
  let f (s t : Fin n) := if s < t then G.dist s t else 0
  have hp (s t) : G.dist s t = f s t + f t s := by
    rcases lt_trichotomy s t with h | h | h
    · simp [f, h, h.not_gt]
    · simp [f, h]
    · simp [f, h, h.not_gt, SimpleGraph.dist_comm (G := G) (u := s) (v := t)]
  have hs : (∑ s, ∑ t, G.dist s t) = 2 * ∑ s, ∑ t, f s t := by
    simp_rw [hp, sum_add_distrib]
    rw [sum_comm (f := fun s t => f t s), two_mul]
  unfold wiener
  rw [hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

set_option maxHeartbeats 800000 in
/-- Exact test for every oriented edge with endpoints outside the ports.
The port labels may coincide if there are two free slots there. -/
private lemma test_move (hc : Chemical G)
    (hm : ∀ K : SimpleGraph (Fin n), Chemical K → wiener G ≤ wiener K)
    (hu : G.degree u < 4) (hv : G.degree v < 4) (hcap : u = v → G.degree u ≤ 2)
    (hlink : u = v ∨ G.Adj u v) (hxy : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    let B := G \ edge x y
    let row := fun a b i j z => min (G.dist a z) (min (1 + G.dist i z) (G.dist a b + 1 + G.dist j z))
    let f := row u v x y
    let g := row v u y x
    let via := fun s t => min (f s + f t) (g s + g t)
    let cost := fun s t =>
      let d := G.dist s t
      let survives := fun i => ∃ p : B.Walk s t, p.length = d + i
      if survives 0 then 0 else min (via s t - d) (if survives 1 then 1 else 1 + G.dist u v)
    (∑ s, ∑ t, (G.dist s t - via s t)) ≤ ∑ s, ∑ t, cost s t := by
  intro B row f g via cost
  let K := B ⊔ edge u x ⊔ edge v y
  have sub : B ≤ K := le_sup_left.trans le_sup_left
  have hx : K.Adj u x := .inl (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hux⟩))
  have hy : K.Adj v y := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hvy⟩)
  have link : u = v ∨ K.Adj u v := by
    refine hlink.imp_right fun h => sub ⟨h, ?_⟩
    simp [edge_adj,hux,huy]
  have hr (a b : Fin n) (hab : G.Adj a b) :
      K.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    by_cases h : (edge x y).Adj a b
    · exact .inr ((edge_adj ..).mp h).1
    · exact .inl (sub ⟨hab,h⟩)
  have huv : K.Reachable u v := link.elim (fun h => h ▸ Reachable.refl _) Adj.reachable
  have reach := hx.symm.reachable.trans (huv.trans hy.reachable)
  have transfer {a b : Fin n} (p : G.Walk a b) : K.Reachable a b := by
    induction p with
    | nil => exact .refl _
    | cons he _ ih =>
      rcases hr _ _ he with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.reachable.trans ih
      · exact reach.trans ih
      · exact reach.symm.trans ih
  have hh : K.Connected := by
    have := hc.1.nonempty
    exact ⟨fun a b => (hc.1 a b).elim transfer⟩
  have hl : K.dist u v = G.dist u v ∧ G.dist u v ≤ 1 := by
    rcases link with he | he
    · simp [he]
    · have hg := hlink.resolve_left he.ne
      simp [dist_eq_one_iff_adj.mpr he,dist_eq_one_iff_adj.mpr hg]
  have hs (a b : Fin n) (h : K.Adj a b) :
      B.Adj a b ∨ (a = u ∧ b = x) ∨ (a = x ∧ b = u) ∨ (a = v ∧ b = y) ∨ (a = y ∧ b = v) := by
    rcases h with ((h|h)|h)
    · exact .inl h
    · rcases ((edge_adj ..).mp h).1 with e | e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr ((edge_adj ..).mp h).1))
  have r₁ (z : Fin n) : K.dist u z = f z := by
    apply port_row hc.1 hh hr _ hx hy hl.1 hl.2
    exact fun a b h => (hs a b h).imp_left fun w => w.1
  have r₂ (z : Fin n) : K.dist v z = g z := by
    refine port_row hc.1 hh (fun a b h => (hr a b h).imp_right Or.symm) ?_ hy hx ?_ ?_ z
    · intro a b h
      rcases hs a b h with e | e | e | e | e
      · exact .inl e.1
      · exact .inr (.inr (.inr (.inl e)))
      · exact .inr (.inr (.inr (.inr e)))
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
    · rw [SimpleGraph.dist_comm (G := K), SimpleGraph.dist_comm (G := G)]
      exact hl.1
    · rw [SimpleGraph.dist_comm]
      exact hl.2
  have step (a b : Fin n) (h : K.Adj a b) :
      B.Adj a b ∨ a = u ∨ a = v ∨ b = u ∨ b = v := by
    rcases hs a b h with e | e | e | e | e
    · exact .inl e
    · exact .inr (.inl e.1)
    · exact .inr (.inr (.inr (.inl e.2)))
    · exact .inr (.inr (.inl e.1))
    · exact .inr (.inr (.inr (.inr e.2)))
  have better := hm K ⟨hh, allowed hc hxy hu hv hcap hux hvy rfl⟩
  have pair (s t : Fin n) :
      K.dist s t + (G.dist s t - via s t) = G.dist s t + cost s t := by
    have eq := avoid_or_visit B hh sub step s t
    dsimp only at eq
    rw [r₁, r₁, r₂, r₂] at eq
    rw [eq]
    have hacc := account (x := x) (y := y) hc.1 hl.2 s t (via s t)
    have left : via s t ≤ 1 + G.dist x s + (G.dist u v + 1 + G.dist y t) := by
      exact min_le_of_left_le (Nat.add_le_add (min_le_of_right_le (min_le_left _ _))
        (min_le_of_right_le (min_le_right _ _)))
    have right : via s t ≤ G.dist u v + 1 + G.dist y s + (1 + G.dist x t) := by
      exact min_le_of_left_le (Nat.add_le_add (min_le_of_right_le (min_le_right _ _))
        (min_le_of_right_le (min_le_left _ _)))
    have donePair := hacc left right
    dsimp only at donePair
    dsimp only [cost, via] at *
    split_ifs at * <;> assumption
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ => pair s t
  simp only [Finset.sum_add_distrib, ← twice_wiener] at eq
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.lean (via LTS Wiki)
private theorem closed_finset_eq_univ {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  obtain ⟨w,hw⟩ := hne
  apply Finset.eq_univ_of_forall
  intro v
  have h := (reachable_iff_reflTransGen w v).mp (hconn w v)
  induction h with
  | refl => exact hw
  | tail _ e ih => exact hclosed _ ih _ e

private theorem deficient_size {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n))
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    S.card ≤ 3 := by
  by_contra hbig
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu⟩ := hne
  have hdu := (hmem u).mp hu
  have hcu := hdeg u hu
  have hsize : S.card = 4 := by omega
  have hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro w hw v hv
    have hd := (hmem w).mp hw
    have hde := hdeg w hw
    have he : S.erase w = G.neighborFinset w := by
      apply Finset.eq_of_subset_of_card_le (hsubset w hw)
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw]
      omega
    have hv' : v ∈ S.erase w := he ▸ (G.mem_neighborFinset w v).mpr hv
    exact Finset.mem_of_mem_erase hv'
  have hfull := closed_finset_eq_univ G hc.1 S ⟨u,hu⟩ hclosed
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hsize
  omega

/-- A nonempty clique of deficient vertices has total deficiency two or four.
Evenness comes from the handshaking lemma, and connectedness supplies
at least one edge leaving the proper clique. -/
private theorem deficit_two_or_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (∑ v, (4 - G.degree v)) = 2 ∨ (∑ v, (4 - G.degree v)) = 4 := by
  have hs := deficient_size hn G hc S hmem hcl
  have hp : 0 < S.card := Finset.card_pos.mpr hne
  have hproper : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hcross : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
    by_contra hn
    push Not at hn
    apply hproper
    apply closed_finset_eq_univ G hc.1 S hne
    intro u hu v hv
    by_contra hv'
    exact hn u hu v hv' hv
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu,v,hv,hadj⟩ := hcross
  have hdu : S.card ≤ G.degree u := by
    have hss : insert v (S.erase u) ⊆ G.neighborFinset u := by
      intro w hw
      rcases Finset.mem_insert.mp hw with he|hw
      · rw [he]
        exact (G.mem_neighborFinset u v).mpr hadj
      · exact hsubset u hu hw
    have hv' : v ∉ S.erase u := fun he => hv (Finset.mem_of_mem_erase he)
    have h := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu,
      card_neighborFinset_eq_degree] at h
    omega
  have hbound : ∀ w ∈ S, 4 - G.degree w ≤ 5 - S.card := by
    intro w hw
    have h := hdeg w hw
    omega
  have hstrict : 4 - G.degree u < 5 - S.card := by omega
  have htotal : (∑ w ∈ S, (4 - G.degree w)) < S.card * (5 - S.card) := by
    have h := Finset.sum_lt_sum hbound ⟨u,hu,hstrict⟩
    simpa using h
  have hsum : (∑ w ∈ S, (4 - G.degree w)) = ∑ w, (4 - G.degree w) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro w _ hw
    have h := hc.2 w
    have hn : ¬ G.degree w < 4 := fun hlt => hw ((hmem w).mpr hlt)
    omega
  have hupper : S.card * (5 - S.card) ≤ 6 := by
    interval_cases h : S.card <;> omega
  have hpositive : 0 < ∑ w, (4 - G.degree w) := by
    have h := (hmem u).mp hu
    have hl := Finset.single_le_sum (f := fun w => 4-G.degree w)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum' : (∑ w, (4 - G.degree w)) + (∑ w, G.degree w) = 4 * n := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ w : Fin n, (4 - G.degree w) + G.degree w = 4 :=
      fun w => Nat.sub_add_cancel (hc.2 w)
    simp [h, Nat.mul_comm]
  rw [hsum] at htotal
  omega


/-- With total deficit 2, handle the graphs for which every allowed split
has losses at least as large as its savings. A different competitor is allowed. -/
def H1 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 2 →
  (∀ u v : Fin n, G.degree u < 4 → G.degree v < 4 →
    (u = v → G.degree u ≤ 2) → ∀ x y, G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    let B := G \ edge x y
    let row := fun a b i j z => min (G.dist a z) (min (1 + G.dist i z) (G.dist a b + 1 + G.dist j z))
    let f := row u v x y
    let g := row v u y x
    let via := fun s t => min (f s + f t) (g s + g t)
    let cost := fun s t =>
      let d := G.dist s t
      let survives := fun i => ∃ p : B.Walk s t, p.length = d + i
      if survives 0 then 0 else min (via s t - d) (if survives 1 then 1 else 1 + G.dist u v)
    (∑ s, ∑ t, (G.dist s t - via s t)) ≤ ∑ s, ∑ t, cost s t) →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- With total deficit 4, handle the graphs for which every allowed split
has losses at least as large as its savings. A different competitor is allowed. -/
def H2 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 4 →
  (∀ u v : Fin n, G.degree u < 4 → G.degree v < 4 →
    (u = v → G.degree u ≤ 2) → ∀ x y, G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    let B := G \ edge x y
    let row := fun a b i j z => min (G.dist a z) (min (1 + G.dist i z) (G.dist a b + 1 + G.dist j z))
    let f := row u v x y
    let g := row v u y x
    let via := fun s t => min (f s + f t) (g s + g t)
    let cost := fun s t =>
      let d := G.dist s t
      let survives := fun i => ∃ p : B.Walk s t, p.length = d + i
      if survives 0 then 0 else min (via s t - d) (if survives 1 then 1 else 1 + G.dist u v)
    (∑ s, ∑ t, (G.dist s t - via s t)) ≤ ∑ s, ∑ t, cost s t) →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 →
    type_of% @OMA.S_chemical_graph_minimum_wiener_index_four_regular.main := by
  intro h1 h2 n hn G hc hmin x
  by_contra hne
  have hlt : G.degree x < 4 := by
    have h := hc.2 x
    omega
  have hcl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v :=
    fun u v hu hv huv => deficient_clique G hc hmin u v hu hv huv
  let S := (Finset.univ.filter fun v : Fin n => G.degree v < 4)
  have hmem : ∀ v, v ∈ S ↔ G.degree v < 4 := by intro v; simp [S]
  have hs : S.Nonempty := ⟨x,(hmem x).mpr hlt⟩
  have hcl' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v :=
    fun u hu v hv huv => hcl u v ((hmem u).mp hu) ((hmem v).mp hv) huv
  have stable : ∀ u v : Fin n, G.degree u < 4 → G.degree v < 4 →
    (u = v → G.degree u ≤ 2) → ∀ x y, G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    let B := G \ edge x y
    let row := fun a b i j z => min (G.dist a z) (min (1 + G.dist i z) (G.dist a b + 1 + G.dist j z))
    let f := row u v x y
    let g := row v u y x
    let via := fun s t => min (f s + f t) (g s + g t)
    let cost := fun s t =>
      let d := G.dist s t
      let survives := fun i => ∃ p : B.Walk s t, p.length = d + i
      if survives 0 then 0 else min (via s t - d) (if survives 1 then 1 else 1 + G.dist u v)
    (∑ s, ∑ t, (G.dist s t - via s t)) ≤ ∑ s, ∑ t, cost s t := by
    intro u v hu hv hcap a b hab hua hub hva hvb
    have link : u = v ∨ G.Adj u v := or_iff_not_imp_left.mpr (hcl u v hu hv)
    exact test_move hc hmin hu hv hcap link hab hua hub hva hvb
  rcases deficit_two_or_four hn G hc S hs hmem hcl' with h|h
  · obtain ⟨H,hH,hW⟩ := h1 n hn G hc hcl h stable
    exact (not_lt_of_ge (hmin H hH)) hW
  · obtain ⟨H,hH,hW⟩ := h2 n hn G hc hcl h stable
    exact (not_lt_of_ge (hmin H hH)) hW

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R2
