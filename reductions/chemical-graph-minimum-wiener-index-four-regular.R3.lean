import OMAStatements.S_chemical_graph_minimum_wiener_index_four_regular

/-!
# Shifting an edge toward a deficient vertex

Credit: @Alex-Bouchet. Knor, Škrekovski and Tepeh, Conjecture 2 (arXiv:2303.11405).
For x-u-v with room at v, replace xu by xv. Count ordered pairs admitting a
geodesic through x-u-v against pairs forced to cross xu toward the strict
u-side of uv. The test uses only G. It also bounds the number of vertices
on the v-side that can be reached optimally via x-u-v from at least one source.

The clique argument is from @mrjohnson27 (R1). The deletion and parity
lemmas are from the edge-split work in R2 and R1.H2.R2, with sources below.
-/
namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3

open SimpleGraph Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/chemical-graph-minimum-wiener-index-four-regular.R2.lean (via LTS Wiki, @djinyus)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/chemical-graph-minimum-wiener-index-four-regular.R2.lean (via LTS Wiki, @djinyus)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/chemical-graph-minimum-wiener-index-four-regular.R1.H2.R2.lean (via LTS Wiki)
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


/-- The shift is legal and leaves u deficient. -/
private lemma legal_shift (hc : Chemical G) (hxu : G.Adj x u) (huv : G.Adj u v)
    (hxv : x ≠ v) (hv : G.degree v < 4)
    (hH : H = G \ edge x u ⊔ edge x v) :
    Chemical H ∧ H.degree u < 4 ∧ H.degree v ≤ G.degree v + 1 := by
  let B := G \ edge x u
  have sub : B ≤ H := by rw [hH]; exact le_sup_left
  have hvx : H.Adj x v := by
    rw [hH]
    exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hxv⟩)
  have link : H.Adj u v := sub ⟨huv, by simp [edge_adj, hxv.symm, hxu.ne.symm]⟩
  have r := hvx.reachable.trans link.symm.reachable
  have transfer {a b : Fin n} (p : G.Walk a b) : H.Reachable a b := by
    induction p with
    | nil => exact .refl _
    | @cons a c b he _ ih =>
      by_cases cut : (edge x u).Adj a c
      · rcases ((edge_adj ..).mp cut).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact r.trans ih
        · exact r.symm.trans ih
      · exact (show H.Adj a c from sub ⟨he,cut⟩).reachable.trans ih
  have hh : H.Connected := by
    have := hc.1.nonempty
    exact ⟨fun a b => (hc.1 a b).elim transfer⟩
  have cap (a : Fin n) :
      H.degree a + (if a = x ∨ a = u then 1 else 0) ≤
        G.degree a + (if a = x ∨ a = v then 1 else 0) := by
    have h₁ : B.degree a + (if a = x ∨ a = u then 1 else 0) ≤ G.degree a := by
      convert cut_degree hxu a using 1
    have h₂ : H.degree a ≤ B.degree a + (if a = x ∨ a = v then 1 else 0) := by
      rw [hH]
      have unique (K : SimpleGraph (Fin n)) (i j : Fintype (K.neighborSet a)) :
          @SimpleGraph.degree _ K a i = @SimpleGraph.degree _ K a j :=
        congrArg (fun t => @SimpleGraph.degree _ K a t) (Subsingleton.elim _ _)
      convert degree_sup_edge_bound B x v a hxv using 1
      · apply unique (B ⊔ edge x v)
      · exact congrArg (fun t => t + if a = x ∨ a = v then 1 else 0) (unique B _ _)
    omega
  refine ⟨⟨hh, ?_⟩, ?_, ?_⟩
  · intro a
    have h := cap a
    have d := hc.2 a
    by_cases ha : a = v
    · subst a
      simp only [or_true, if_true] at h
      omega
    · split_ifs at h <;> grind
  · have h := cap u
    have d := hc.2 u
    simp [hxu.ne.symm, huv.ne] at h
    omega
  · have h := cap v
    simp [hxv.symm, huv.ne.symm] at h
    omega

/-- An old prefix to x that uses xu can instead stop at v with no extra cost.
This is why the upper bound uses the old metric even on both sides of xv. -/
private lemma via_shift (hc : G.Connected) (hh : H.Connected)
    (huv : G.Adj u v) (hxv : x ≠ v) (hH : H = G \ edge x u ⊔ edge x v)
    (s t : Fin n) : H.dist s t ≤ G.dist x s + 1 + G.dist v t := by
  have sub : G \ edge x u ≤ H := by rw [hH]; exact le_sup_left
  have link : H.Adj u v := sub ⟨huv, by simp [edge_adj, hxv.symm, huv.ne.symm]⟩
  have step : H.Adj x v := by
    rw [hH]
    exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hxv⟩)
  have row (z : Fin n) : H.dist v z ≤ G.dist v z := by
    have lip (a b : Fin n) (hab : G.Adj a b) : H.dist v b ≤ H.dist v a + 1 := by
      by_cases cut : (edge x u).Adj a b
      · have d₁ := dist_eq_one_iff_adj.mpr link.symm
        have d₂ := dist_eq_one_iff_adj.mpr step.symm
        rcases ((edge_adj ..).mp cut).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
      · have e : H.Adj a b := sub ⟨hab,cut⟩
        exact (hh.dist_triangle (v := a)).trans (by rw [dist_eq_one_iff_adj.mpr e])
    have walk {a b : Fin n} (p : G.Walk a b) : H.dist v b ≤ H.dist v a + p.length := by
      induction p with
      | nil => exact le_rfl
      | cons he _ ih =>
        rw [Walk.length_cons]
        have := lip _ _ he
        omega
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v z
    simpa only [dist_self,zero_add,hp] using walk p
  have pref : H.dist v s ≤ G.dist x s + 1 := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x s
    rcases forced_crossing (x := x) (y := u) hc p with ⟨q,hq⟩ | h | h
    · have h₁ := (q.reachable.dist_anti sub).trans (dist_le q)
      have h₂ : H.dist v s ≤ H.dist v x + H.dist x s := hh.dist_triangle
      rw [dist_eq_one_iff_adj.mpr step.symm] at h₂
      omega
    · have h₁ : G.dist v s ≤ G.dist v u + G.dist u s := hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr huv.symm] at h₁
      have := row s
      omega
    · omega
  have h : H.dist s t ≤ H.dist s v + H.dist v t := hh.dist_triangle
  rw [SimpleGraph.dist_comm (G := H) (u := s) (v := v)] at h
  exact h.trans (Nat.add_le_add pref (row t))

/-- Classify a walk in the new graph using the old metric. A pair of
opposite traversals of xv can be cancelled, which gives the last bound. -/
private lemma routes (hc : G.Connected) (hH : H = G \ edge x u ⊔ edge x v)
    {s t : Fin n} (p : H.Walk s t) :
    (∃ q : (G \ edge x u).Walk s t, q.length = p.length) ∨
    G.dist x s + 1 + G.dist v t ≤ p.length ∨
    G.dist v s + 1 + G.dist x t ≤ p.length ∨ G.dist s t + 2 ≤ p.length := by
  have sub : G \ edge x u ≤ G := sdiff_le
  induction p with
  | nil => exact .inl ⟨.nil, rfl⟩
  | @cons a c b he p ih =>
    rw [Walk.length_cons]
    rw [hH] at he
    rcases he with e | e
    · have move (z : Fin n) : G.dist z a ≤ G.dist z c + 1 :=
        (hc.dist_triangle (v := c)).trans (by rw [dist_eq_one_iff_adj.mpr e.1.symm])
      rcases ih with ⟨q,hq⟩ | h | h | h
      · exact .inl ⟨.cons e q, by rw [Walk.length_cons,hq]⟩
      · right; left; have := move x; omega
      · right; right; left; have := move v; omega
      · right; right; right
        have h₁ : G.dist a b ≤ G.dist a c + G.dist c b := hc.dist_triangle
        rw [dist_eq_one_iff_adj.mpr e.1] at h₁
        omega
    · right
      rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals
        rcases ih with ⟨q,hq⟩ | h | h | h
        · have lo := (q.reachable.dist_anti sub).trans (dist_le q)
          simp only [dist_self] at *
          omega
        all_goals (simp only [dist_self] at *; omega)

private lemma pair_lower (hc : G.Connected) (hh : H.Connected)
    (hxu : G.Adj x u) (huv : G.Adj u v)
    (hH : H = G \ edge x u ⊔ edge x v) (s t : Fin n) :
    let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
    let costs := fun s t =>
      if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
        ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
    G.dist s t + (costs s t + costs t s) ≤ H.dist s t + (saves s t + saves t s) := by
  intro saves costs
  have sym := SimpleGraph.dist_comm (G := G) (u := t) (v := s)
  have tri (a b c : Fin n) : G.dist a b ≤ G.dist c a + G.dist c b := by
    rw [SimpleGraph.dist_comm (G := G) (u := c) (v := a)]
    exact hc.dist_triangle
  have from_u (a : Fin n) : G.dist u a ≤ 1 + G.dist v a :=
    (hc.dist_triangle (v := v)).trans (by rw [dist_eq_one_iff_adj.mpr huv])
  have no_loss (a b : Fin n) (le : H.dist a b ≤ G.dist a b) : costs a b = 0 := by
    unfold costs
    apply if_neg
    rintro ⟨eq,lt,no⟩
    have du := tri a b u
    have dx := tri a b x
    have da := from_u a
    obtain ⟨p,hp⟩ := hh.exists_walk_length_eq_dist a b
    rcases routes hc hH p with ⟨q,hq⟩ | h | h | h
    · have lo := (q.reachable.dist_anti (show G \ edge x u ≤ G from sdiff_le)).trans (dist_le q)
      exact no ⟨q,by omega⟩
    all_goals omega
  by_cases inc : G.dist s t < H.dist s t
  · have a := tri s t u
    have b := tri s t x
    unfold costs
    split_ifs with h k
    · obtain ⟨eq,_,_⟩ := h
      obtain ⟨eq',_,_⟩ := k
      omega
    all_goals omega
  rw [no_loss s t (by omega), no_loss t s (by
    rw [sym,SimpleGraph.dist_comm (G := H) (u := t) (v := s)]; omega)]
  have through (i j : Fin n) : G.dist i j ≤ G.dist x i + 2 + G.dist v j := by
    have tx := tri i j x
    have xu : G.dist x j ≤ G.dist x u + G.dist u j := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hxu] at xu
    have := from_u j
    omega
  obtain ⟨p,hp⟩ := hh.exists_walk_length_eq_dist s t
  rcases routes hc hH p with ⟨q,hq⟩ | h | h | h
  · have lo := (q.reachable.dist_anti (show G \ edge x u ≤ G from sdiff_le)).trans (dist_le q)
    omega
  · have := through s t
    unfold saves
    split_ifs <;> omega
  · have := through t s
    unfold saves
    split_ifs <;> omega
  · omega

/-- Only one orientation can save distance. A loss forces the deleted edge
in every geodesic, and on its exit side u must be strictly closer than v. -/
private lemma pair_budget (hc : G.Connected) (hh : H.Connected)
    (hxu : G.Adj x u) (huv : G.Adj u v) (hxv : x ≠ v)
    (hH : H = G \ edge x u ⊔ edge x v) (s t : Fin n) :
    let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
    let costs := fun s t =>
      if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
        ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
    H.dist s t + (saves s t + saves t s) ≤ G.dist s t + (costs s t + costs t s) := by
  intro saves costs
  have sub : G \ edge x u ≤ H := by rw [hH]; exact le_sup_left
  have sym := SimpleGraph.dist_comm (G := G) (u := t) (v := s)
  have st := via_shift hc hh huv hxv hH s t
  have ts := via_shift hc hh huv hxv hH t s
  rw [SimpleGraph.dist_comm (G := H) (u := t) (v := s)] at ts
  have axis (z : Fin n) : G.dist v z ≤ 1 + G.dist u z := by
    exact (hc.dist_triangle (v := u)).trans (by rw [dist_eq_one_iff_adj.mpr huv.symm])
  have tri (a b c : Fin n) : G.dist a b ≤ G.dist c a + G.dist c b := by
    rw [SimpleGraph.dist_comm (G := G) (u := c) (v := a)]
    exact hc.dist_triangle
  have unique : ¬ (G.dist s t = G.dist x s + 2 + G.dist v t ∧
      G.dist t s = G.dist x t + 2 + G.dist v s) := by
    have := tri s t x
    have := tri s t v
    omega
  by_cases a : G.dist s t = G.dist x s + 2 + G.dist v t
  · have b := fun h => unique ⟨a,h⟩
    simp only [saves, if_pos a, if_neg b]
    omega
  by_cases b : G.dist t s = G.dist x t + 2 + G.dist v s
  · simp only [saves, if_neg a, if_pos b]
    omega
  simp only [saves, if_neg a, if_neg b, add_zero]
  by_cases h : H.dist s t ≤ G.dist s t
  · omega
  have forced (i j : Fin n) (lt : G.dist i j < H.dist i j) :
      ¬ ∃ p : (G \ edge x u).Walk i j, p.length = G.dist i j := by
    rintro ⟨q,hq⟩
    exact lt.not_ge ((q.reachable.dist_anti sub).trans ((dist_le q).trans_eq hq))
  have no := forced s t (by omega)
  have no' := forced t s (by rw [sym, SimpleGraph.dist_comm (G := H) (u := t) (v := s)]; omega)
  have through (i j : Fin n) : G.dist i j ≤ G.dist x i + 1 + G.dist u j := by
    have h₁ := tri i j x
    have h₂ : G.dist x j ≤ G.dist x u + G.dist u j := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hxu] at h₂
    omega
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist s t
  rcases forced_crossing (x := x) (y := u) hc p with ⟨q,hq⟩ | he | he
  · exact (no ⟨q,hq.trans hp⟩).elim
  · have up := through s t
    have step := axis t
    have hcst : costs s t = 1 := if_pos ⟨by omega,by omega,no⟩
    omega
  · have up := through t s
    have step := axis s
    have hcts : costs t s = 1 := if_pos ⟨by omega,by omega,no'⟩
    omega

/-- Exact change of the Wiener index for the transfer xu ↦ xv. The sums count
one orientation per affected unordered pair. No distances in the new graph
are needed on the right or in the two counts. -/
lemma shift_budget (hc : G.Connected) (hh : H.Connected)
    (hxu : G.Adj x u) (huv : G.Adj u v) (hxv : x ≠ v)
    (hH : H = G \ edge x u ⊔ edge x v) :
    let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
    let costs := fun s t =>
      if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
        ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
    wiener H + (∑ s, ∑ t, saves s t) = wiener G + (∑ s, ∑ t, costs s t) := by
  intro saves costs
  have pair (s t : Fin n) :
      H.dist s t + (saves s t + saves t s) = G.dist s t + (costs s t + costs t s) :=
    le_antisymm (pair_budget hc hh hxu huv hxv hH s t) (pair_lower hc hh hxu huv hH s t)
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ => pair s t
  simp only [Finset.sum_add_distrib, ← twice_wiener] at hs
  rw [Finset.sum_comm (f := fun s t => saves t s),
    Finset.sum_comm (f := fun s t => costs t s)] at hs
  omega

/-- For at least one source nearer x than u, the geodesics via x-u-v
cannot cover more of the strict v-side than the part of the u-side
strictly nearer to u than to x. Every remaining v-side vertex has a
strict shortcut. In particular this rules out a bridge uv with the
v-side at least as large as the u-side and x on the u-side. -/
lemma shortcuts (hc : G.Connected) (hxu : G.Adj x u) (huv : G.Adj u v) :
    let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
    let costs := fun s t =>
      if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
        ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
    (∑ s, ∑ t, saves s t) ≤ (∑ s, ∑ t, costs s t) →
    ∃ s, G.dist x s < G.dist u s ∧
      (∑ t, if G.dist v t < G.dist u t then (1:ℕ) else 0) ≤
        (∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0) +
        (∑ t, if G.dist v t < G.dist u t ∧ G.dist s t < G.dist x s + 2 + G.dist v t
          then (1:ℕ) else 0) := by
  intro saves costs budget
  let S := Finset.univ.filter fun s => G.dist x s < G.dist u s
  let capacity := ∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0
  have tri (a b c : Fin n) : G.dist a b ≤ G.dist c a + G.dist c b := by
    rw [SimpleGraph.dist_comm (G := G) (u := c) (v := a)]
    exact hc.dist_triangle
  have cost_spec (s t : Fin n) (h : costs s t ≠ 0) :
      s ∈ S ∧ G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t := by
    unfold costs at h
    split at h
    · next cond =>
      have a := tri s t u
      have b := tri s t x
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,cond.2.1,by omega⟩
    · contradiction
  have cap (s : Fin n) : (∑ t, costs s t) ≤ capacity := by
    apply Finset.sum_le_sum
    intro t _
    by_cases hz : costs s t = 0
    · rw [hz]; exact Nat.zero_le _
    · rw [if_pos (cost_spec s t hz).2]
      unfold costs
      split <;> omega
  have all_costs : (∑ s ∈ S, ∑ t, costs s t) = ∑ s, ∑ t, costs s t := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro s _ h
    exact Finset.sum_eq_zero fun t _ => by
      by_contra ht
      exact h (cost_spec s t ht).1
  obtain ⟨s,hs,small⟩ : ∃ s ∈ S, (∑ t, saves s t) ≤ capacity := by
    by_contra! h
    have ne : S.Nonempty := ⟨x, by simp [S,dist_eq_one_iff_adj.mpr hxu.symm]⟩
    have bad : (∑ s ∈ S, ∑ t, costs s t) < ∑ s ∈ S, ∑ t, saves s t :=
      Finset.sum_lt_sum_of_nonempty ne fun s hs => (cap s).trans_lt (h s hs)
    rw [all_costs] at bad
    exact (not_lt_of_ge budget) (bad.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)))
  refine ⟨s,(Finset.mem_filter.mp hs).2,?_⟩
  apply le_trans _ (Nat.add_le_add_right small _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have tx := tri s t x
  have tu : G.dist x t ≤ G.dist x u + G.dist u t := hc.dist_triangle
  have tv : G.dist u t ≤ G.dist u v + G.dist v t := hc.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hxu] at tu
  rw [dist_eq_one_iff_adj.mpr huv] at tv
  unfold saves
  split_ifs <;> omega

/-- With one deficient vertex the handshaking identity forces two vacancies. -/
private lemma lone_degree (hn : 5 ≤ n) (hc : Chemical G) (hv : G.degree v < 4)
    (hu : ∀ a, a ≠ v → G.degree a = 4) : G.degree v = 2 := by
  have sm : (∑ a, G.degree a) = (∑ a ∈ Finset.univ.erase v, (4:ℕ)) + G.degree v := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    congr 1
    exact Finset.sum_congr rfl fun a ha => hu a (Finset.mem_erase.mp ha).1
  have hand := G.sum_degrees_eq_twice_card_edges
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  have pos := hc.1.preconnected.degree_pos_of_nontrivial v
  rw [Finset.sum_const, smul_eq_mul] at sm
  omega

private lemma tie_clique (hc : Chemical H)
    (hm : ∀ K : SimpleGraph (Fin n), Chemical K → wiener H ≤ wiener K)
    (hu : H.degree u < 4) (hxu : G.Adj x u)
    (hH : H = G \ edge x u ⊔ edge x v)
    (w : Fin n) (hw : G.degree w < 4) (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w := by
  by_contra no
  have hwx : w ≠ x := by
    intro e
    subst w
    exact no hxu.symm
  have sub : H.neighborFinset w ⊆ G.neighborFinset w := by
    intro a ha
    have e := (H.mem_neighborFinset w a).mp ha
    rw [hH] at e
    apply (G.mem_neighborFinset w a).mpr
    rcases e with e | e
    · exact e.1
    · simp [edge_adj, hwx, hwv] at e
  have hw' : H.degree w < 4 := by
    have h := Finset.card_le_card sub
    simp only [card_neighborFinset_eq_degree] at h
    omega
  have e := deficient_clique H hc hm u w hu hw' hwu.symm
  rw [hH] at e
  rcases e with e | e
  · exact no e.1
  · simp [edge_adj, hwx, hwv] at e


/-- Several deficient vertices. A tie is possible only if every other
deficient vertex apart from the two endpoints already touches u. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ a b, a ≠ b ∧ G.degree a < 4 ∧ G.degree b < 4) →
    (∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b) →
    (∀ x u v, G.Adj x u → G.Adj u v → x ≠ v → G.degree v < 4 →
      let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
      let costs := fun s t =>
        if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
          ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
      let gain := ∑ s, ∑ t, saves s t
      let loss := ∑ s, ∑ t, costs s t
      gain ≤ loss ∧
      (gain = loss → ∀ w, G.degree w < 4 → w ≠ u → w ≠ v → G.Adj u w) ∧
      (∃ s, G.dist x s < G.dist u s ∧
        (∑ t, if G.dist v t < G.dist u t then (1:ℕ) else 0) ≤
          (∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0) +
          (∑ t, if G.dist v t < G.dist u t ∧ G.dist s t < G.dist x s + 2 + G.dist v t
            then (1:ℕ) else 0))) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

/-- Only one deficient vertex. It must have degree two, and even a tie
under a shift would lead to the preceding case of multiple deficiencies. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    ∀ v, G.degree v = 2 → (∀ a, a ≠ v → G.degree a = 4) →
    (∀ x u, G.Adj x u → G.Adj u v → x ≠ v →
      let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
      let costs := fun s t =>
        if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
          ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
      (∑ s, ∑ t, saves s t) < (∑ s, ∑ t, costs s t) ∧
      (∃ s, G.dist x s < G.dist u s ∧
        (∑ t, if G.dist v t < G.dist u t then (1:ℕ) else 0) ≤
          (∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0) +
          (∑ t, if G.dist v t < G.dist u t ∧ G.dist s t < G.dist x s + 2 + G.dist v t
            then (1:ℕ) else 0))) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

lemma multiple (h₁ : H1) (hn : 5 ≤ n) (hc : Chemical G)
    (hm : ∀ K : SimpleGraph (Fin n), Chemical K → wiener G ≤ wiener K)
    (two : ∃ a b, a ≠ b ∧ G.degree a < 4 ∧ G.degree b < 4) : False := by
  have improve := h₁ n hn G hc two (deficient_clique G hc hm)
  suffices ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G by
    obtain ⟨K,hK,lt⟩ := this
    exact lt.not_ge (hm K hK)
  apply improve
  intro x u v hxu huv hxv hv saves costs gain loss
  let H := G \ edge x u ⊔ edge x v
  obtain ⟨ok,hu,_⟩ := legal_shift (H := H) hc hxu huv hxv hv rfl
  have eq : wiener H + gain = wiener G + loss :=
    shift_budget hc.1 ok.1 hxu huv hxv rfl
  have lo := hm H ok
  have budget : gain ≤ loss := by omega
  refine ⟨budget,?_,shortcuts hc.1 hxu huv budget⟩
  intro tie
  have hmin : ∀ K : SimpleGraph (Fin n), Chemical K → wiener H ≤ wiener K := by
    intro K hK
    have := hm K hK
    omega
  exact tie_clique ok hmin hu hxu (v := v) (G := G) rfl

theorem main : H1 → H2 → type_of% @OMA.S_chemical_graph_minimum_wiener_index_four_regular.main := by
  intro h₁ h₂ n hn G hc hm v
  by_contra ne
  have hv : G.degree v < 4 := lt_of_le_of_ne (hc.2 v) ne
  have full (a : Fin n) (ha : a ≠ v) : G.degree a = 4 := by
    by_contra bad
    exact multiple h₁ hn hc hm ⟨a,v,ha,lt_of_le_of_ne (hc.2 a) bad,hv⟩
  have dv := lone_degree hn hc hv full
  suffices ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G by
    obtain ⟨K,hK,lt⟩ := this
    exact lt.not_ge (hm K hK)
  apply h₂ n hn G hc v dv full
  intro x u hxu huv hxv saves costs
  let H := G \ edge x u ⊔ edge x v
  obtain ⟨ok,hu,hv'⟩ := legal_shift (H := H) hc hxu huv hxv hv rfl
  have eq : wiener H + (∑ s, ∑ t, saves s t) = wiener G + (∑ s, ∑ t, costs s t) :=
    shift_budget hc.1 ok.1 hxu huv hxv rfl
  have strict : wiener G < wiener H := by
    by_contra! h
    exact multiple h₁ hn ok (fun K hK => h.trans (hm K hK)) ⟨u,v,huv.ne,hu,by omega⟩
  have budget : (∑ s, ∑ t, saves s t) < ∑ s, ∑ t, costs s t := by omega
  exact ⟨budget,shortcuts hc.1 hxu huv budget.le⟩

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3

