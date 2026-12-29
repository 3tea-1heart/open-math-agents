import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3

-- Step opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R3.H1: hypothesis H1 of reduction opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R3
-- Credit: @amp2600
-- H1 := ∀ g k M : ℕ, 3 < g → 2 < k → 0 < M → ∃ b : ℕ, 0 < b ∧     ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V), S.Nonempty →       b*S.card ≤ (∑ x ∈ S, (S.filter (G.Adj x)).card) →       (∀ x ∈ S, (S.filter (G.Adj x)).card ≤ M*b) →       ∃ H : G.Subgraph, H.verts.Nonempty ∧         (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388979
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R2.lean
-- Almost regular case of Thomassen's problem. See Kühn and Osthus,
-- https://web.mat.bham.ac.uk/D.Osthus/c4final.pdf for the probabilistic approach.
-- Instead add edges greedily, bounding degrees to control short walks.
-- The maximality and transfer arguments adapt @MonMothma1ABY PR #388979
-- and @bravehon8690 in the preceding R2.H2.R2 reduction.

namespace Capped
open SimpleGraph Finset
open scoped Classical
variable {V : Type}

lemma splitEdge {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V)
    (he : e ∈ p.edges) :
    ∃ a b, e = s(a,b) ∧ ∃ l : G.Walk u a, ∃ r : G.Walk b v,
      p.edges = l.edges ++ e :: r.edges := by
  induction p with
  | nil => simp at he
  | @cons x y z h p ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨x, y, rfl, .nil, p, by simp⟩
    obtain ⟨a,b,eq,l,r,hl⟩ := ih he
    exact ⟨a,b,eq,.cons h l,r,by simp [hl]⟩

lemma add_far {H : SimpleGraph V} {x y : V} {g : ℕ}
    (hg : (g : ℕ∞) < H.egirth)
    (far : ∀ p : H.Walk x y, g < p.length) :
    (g : ℕ∞) < (H ⊔ edge x y).egirth := by
  suffices (↑(g+1 : ℕ) : ℕ∞) ≤ (H ⊔ edge x y).egirth from
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self g) this
  apply le_egirth.mpr
  intro u p hp
  have back : ∀ e ∈ p.edges, e ≠ s(x,y) → e ∈ H.edgeSet := by
    intro e he h
    have h' := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at h'
    exact h'.elim id (fun hh => (h (edgeSet_edge_subset hh)).elim)
  suffices g < p.length from by exact_mod_cast Nat.succ_le_of_lt this
  by_cases he : s(x,y) ∈ p.edges
  · obtain ⟨a,b,eq,l,r,cut⟩ := splitEdge p _ he
    have nd := hp.edges_nodup
    rw [cut, List.nodup_append, List.nodup_cons] at nd
    have hl : ∀ e ∈ l.edges, e ∈ H.edgeSet := by
      intro e h
      apply back e (by rw [cut]; simp [h])
      rintro rfl
      exact nd.2.2 _ h s(x,y) (by simp) rfl
    have hr : ∀ e ∈ r.edges, e ∈ H.edgeSet := by
      intro e h
      apply back e (by rw [cut]; simp [h])
      rintro rfl
      exact nd.2.1.1 h
    let q := (r.transfer H hr).append (l.transfer H hl)
    have hq : g < q.length := by
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa using far q.reverse
      · exact far q
    have len := congrArg List.length cut
    simp only [List.length_append, List.length_cons, Walk.length_edges] at len
    simp only [q, Walk.length_append, Walk.length_transfer] at hq
    omega
  · have h : ∀ e ∈ p.edges, e ∈ H.edgeSet :=
      fun e h => back e h (fun eq => he (eq ▸ h))
    have hc : (p.transfer H h).IsCycle := hp.transfer h
    have hh := hg.trans_le (egirth_le_length hc)
    rw [Walk.length_transfer] at hh
    exact_mod_cast hh

variable [Fintype V]

noncomputable def near (H : SimpleGraph V) (x : V) (g : ℕ) : Finset V :=
  univ.filter fun y => ∃ p : H.Walk x y, p.length ≤ g

lemma ball_bound {H : SimpleGraph V} {D : ℕ} (cap : ∀ x, H.degree x ≤ D)
    (x : V) (g : ℕ) : (near H x g).card ≤ (D+1)^g := by
  induction g generalizing x with
  | zero =>
    have h : near H x 0 ⊆ {x} := by
      intro y hy
      obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
      cases p <;> simp_all
    simpa using card_le_card h
  | succ g ih =>
    let B := insert x (H.neighborFinset x)
    have h : near H x (g+1) ⊆ B.biUnion (fun y => near H y g) := by
      intro y hy
      obtain ⟨p,hp⟩ := (mem_filter.mp hy).2
      cases p with
      | nil => exact mem_biUnion.mpr ⟨x, mem_insert_self .., mem_filter.mpr ⟨mem_univ _, .nil, by simp⟩⟩
      | @cons x z y hx p =>
        refine mem_biUnion.mpr ⟨z, mem_insert_of_mem (by simpa using hx), ?_⟩
        exact mem_filter.mpr ⟨mem_univ _, p, by simpa using hp⟩
    have hc : B.card ≤ D+1 := (card_insert_le ..).trans (by simpa using cap x)
    calc
      _ ≤ _ := card_le_card h
      _ ≤ ∑ y ∈ B, (near H y g).card := card_biUnion_le
      _ ≤ ∑ _y ∈ B, (D+1)^g := sum_le_sum (fun y _ => ih y)
      _ = B.card * (D+1)^g := by simp
      _ ≤ (D+1)^(g+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

lemma maximal (G : SimpleGraph V) (D g : ℕ) (hg0 : 0 < g) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (g : ℕ∞) < H.egirth ∧ (∀ x, H.degree x ≤ D) ∧
      ∀ x y, G.Adj x y → H.degree x < D → H.degree y < D → y ∈ near H x g := by
  let P : Set (SimpleGraph V) :=
    {H | H ≤ G ∧ (g : ℕ∞) < H.egirth ∧ ∀ v, H.degree v ≤ D}
  obtain ⟨H,⟨hH,hg,cap⟩,hmax⟩ := P.toFinite.exists_maximal
    (show P.Nonempty from ⟨⊥,bot_le,by simp,by simp⟩)
  refine ⟨H,hH,hg,cap,?_⟩
  intro x y e dx dy
  by_contra h
  have far : ∀ p : H.Walk x y, g < p.length :=
    fun p => lt_of_not_ge fun le => h (mem_filter.mpr ⟨mem_univ _,p,le⟩)
  have hadj : H ⊔ edge x y ∈ P := by
    refine ⟨sup_le hH ((G.edge_le_iff).mpr (Or.inr e)),add_far hg far,?_⟩
    intro v
    simp only [← card_neighborFinset_eq_degree] at dx dy ⊢
    by_cases hv : v = x
    · subst v
      refine le_trans (card_le_card (t := insert y (H.neighborFinset x)) ?_)
        ((card_insert_le _ _).trans dx)
      intro w hw
      simp only [mem_neighborFinset,sup_adj,edge_adj,mem_insert] at hw ⊢
      grind
    by_cases hv' : v = y
    · subst v
      refine le_trans (card_le_card (t := insert x (H.neighborFinset y)) ?_)
        ((card_insert_le _ _).trans dy)
      intro w hw
      simp only [mem_neighborFinset,sup_adj,edge_adj,mem_insert] at hw ⊢
      grind
    · refine le_trans (card_le_card (t := H.neighborFinset v) ?_) (by simpa using cap v)
      intro w hw
      simp only [mem_neighborFinset,sup_adj,edge_adj] at hw ⊢
      grind
  have le := hmax hadj le_sup_left
  have adj : H.Adj x y :=
    le ((sup_adj _ _ x y).mpr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩)))
  exact h (mem_filter.mpr ⟨mem_univ _, .cons adj .nil, by simp; omega⟩)

/-- Either the endpoints are close, or one endpoint pays the entire charge. -/
lemma charge (G H : SimpleGraph V) (D g : ℕ)
    (maxH : ∀ x y, G.Adj x y → H.degree x < D → H.degree y < D → y ∈ near H x g)
    (x y : V) :
    (if G.Adj x y then D else 0) ≤ (if y ∈ near H x g then D else 0) +
      (if G.Adj x y then H.degree x else 0) + (if G.Adj y x then H.degree y else 0) := by
  by_cases e : G.Adj x y
  · rw [if_pos e, if_pos e, if_pos e.symm]
    by_cases h : y ∈ near H x g
    · rw [if_pos h]; omega
    by_cases dx : H.degree x < D
    · have := not_lt.mp (fun dy => h (maxH x y e dx dy))
      omega
    · omega
  · rw [if_neg e]; exact Nat.zero_le _

lemma row (G : SimpleGraph V) (x : V) (c : ℕ) :
    (∑ y, if G.Adj x y then c else 0) = G.degree x * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]

lemma count (G H : SimpleGraph V) (D g A : ℕ) (reg : ∀ x, G.degree x ≤ A)
    (cap : ∀ x, H.degree x ≤ D)
    (maxH : ∀ x y, G.Adj x y → H.degree x < D → H.degree y < D → y ∈ near H x g) :
    (∑ x, G.degree x) * D ≤
      Fintype.card V * ((D+1)^g * D) + A * (∑ x, H.degree x) + A * (∑ x, H.degree x) := by
  have hc := sum_le_sum (s := (univ : Finset V)) (fun x _ =>
      sum_le_sum (s := (univ : Finset V)) (fun y _ => charge G H D g maxH x y))
  simp only [sum_add_distrib, row] at hc
  rw [sum_comm (f := fun x y => if G.Adj y x then H.degree y else 0)] at hc
  simp only [row, ← sum_mul] at hc
  have ha : (∑ x, G.degree x * H.degree x) ≤ A * ∑ x, H.degree x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => Nat.mul_le_mul_right _ (reg x)
  refine hc.trans (Nat.add_le_add (Nat.add_le_add ?_ ha) ha)
  calc
    _ ≤ ∑ _x : V, (D+1)^g * D := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter]
      exact Nat.mul_le_mul_right _ (ball_bound cap x g)
    _ = _ := by simp

/-- The ball term uses half of the lower bound on the total edge charge.
The two remaining terms each cost at most Mb times the new degree sum. -/
lemma average {M k g : ℕ} (G : SimpleGraph V) (hm : 0 < M) (hg : 0 < g)
    (b D : ℕ) (hd : D = 4*M*k) (hb : b = 2*(D+1)^g)
    (dense : b * Fintype.card V ≤ ∑ v, G.degree v) (reg : ∀ v, G.degree v ≤ M*b) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (g : ℕ∞) < H.egirth ∧
      k * Fintype.card V ≤ 2 * H.edgeFinset.card := by
  obtain ⟨H,le,hg',cap,hs⟩ := maximal G D g hg
  refine ⟨H,le,hg',?_⟩
  rw [← sum_degrees_eq_twice_card_edges]
  have h := (Nat.mul_le_mul_right D dense).trans (count G H D g (M*b) reg cap hs)
  have hb' : 0 < b := by rw [hb]; positivity
  have h1 : 0 < 2 * (M*b) := by positivity
  apply Nat.le_of_mul_le_mul_left _ h1
  apply Nat.le_of_add_le_add_left (a := Fintype.card V * ((D+1)^g * D))
  calc
    _ = b * Fintype.card V * D := by rw [hb, hd]; ring
    _ ≤ _ := h
    _ = _ := by ring

omit [Fintype V] in
lemma deg_induced (G : SimpleGraph V) (S : Finset V) (x : ↥S) :
    (G.induce (S : Set V)).degree x = (S.filter (G.Adj x)).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  change (S.attach.filter fun y => G.Adj x.val y.val).card = _
  rw [filter_attach (G.Adj x.val) S, card_map, card_attach]

omit [Fintype V] in
lemma transport {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : H.Copy G) {k g : ℕ}
    (hd : k * Fintype.card W ≤ 2 * H.edgeFinset.card) (hg : (g : ℕ∞) < H.egirth) :
    ∃ F : G.Subgraph, F.verts.Nonempty ∧
      (k : ℝ) ≤ 2 * (F.edgeSet.ncard : ℝ) / (F.verts.ncard : ℝ) ∧ (g : ℕ∞) < F.coe.egirth := by
  have hn : (⊤ : H.Subgraph).verts.Nonempty := by simp
  refine ⟨(⊤ : H.Subgraph).map f.toHom, hn.image _, ?_, ?_⟩
  · rw [Subgraph.edgeSet_map,Set.ncard_image_of_injective _ (Sym2.map.injective f.injective),
        Subgraph.map_verts,Set.ncard_image_of_injective _ f.injective,
        Subgraph.verts_top,Subgraph.edgeSet_top,Set.ncard_univ,Nat.card_eq_fintype_card,
        ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_edgeSet]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card W)).mpr
    exact_mod_cast hd
  · rw [← (f.isoSubgraphMap ⊤).egirth_eq, Subgraph.topIso.egirth_eq]
    exact hg

end Capped

open Capped SimpleGraph Finset in
theorem OMA.solution : OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3.H1 := by
  classical
  intro g k M hg _hk hm
  let D := 4*M*k
  let b := 2*(D+1)^g
  refine ⟨b,by unfold b; positivity,?_⟩
  intro V _ G S hs dense cap
  let : Nonempty ↥S := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  let F := G.induce (S : Set V)
  have reg : ∀ x, F.degree x ≤ M*b := by
    intro x
    exact (deg_induced G S x).trans_le (cap _ x.property)
  have dense' : b * Fintype.card ↥S ≤ ∑ x, F.degree x := by
    rw [Fintype.card_coe]
    refine dense.trans ?_
    rw [← sum_attach S]
    exact le_of_eq (sum_congr rfl fun x _ => (deg_induced G S x).symm)
  obtain ⟨H,le,hg',hd⟩ := average F hm (by omega : 0 < g) b D rfl rfl dense' reg
  exact transport G H ((Copy.induce G (S : Set V)).comp (Copy.ofLE H F le)) hd hg'
