import OMAStatements.S_arxiv_2007_06066

/-!
# Diamond reduction for linear arboricity

Credit @PythonProgrammer77. See board note 3305114. The two hypotheses separate
a local lifting of path colorings from the sparse case. The graph used for lifting
is specified completely, with the old vertex set and one or two isolated vertices.
The proof below establishes preservation of degeneracy, the degree bound, strict
descent, and the strengthened local sparsity inequality in the second hypothesis.
-/

namespace OMA.R_arxiv_2007_06066_R3

open OMA.S_arxiv_2007_06066
open Finset SimpleGraph

/-- Lift a coloring of a triangle to the diamond it replaces. The set A consists
of all common neighbors of x and y. For two such neighbors use x as the third
triangle vertex and transfer to x any remaining outside edge of y. For three,
the new triangle is A itself. Both x and y then become isolated. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n)
    (A T : Finset (Fin n)) (K : SimpleGraph (Fin n)),
    IsDegenerate G 2 → G.maxDegree ≤ 4 → G.Adj x y →
    (∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) → 2 ≤ A.card → A.card ≤ 3 →
    T = (if A.card = 2 then insert x A else A) →
    (∀ u v, K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u)))) →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring K c) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

/-- Sparse case. Every edge belongs to at most one triangle. Every set of at
least four vertices spans at most twice its size minus four edges. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → G.maxDegree ≤ 4 →
    (∀ x y a b, G.Adj x y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    (∀ s : Finset (Fin n), 4 ≤ s.card →
      ∑ u ∈ s, (s.filter (G.Adj u)).card ≤ 4 * s.card - 8) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

variable {n : ℕ} {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel K.Adj]
  {x y : Fin n} {A T : Finset (Fin n)}

/-- The two centers have at most one extra neighbor each. -/
lemma spare_edges (h : G.maxDegree ≤ 4) (hxy : G.Adj x y)
    (ha : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) (h2 : 2 ≤ A.card) :
    A.card ≤ 3 ∧ ((G.neighborFinset x) \ insert y A).card ≤ 1 := by
  have hs : insert y A ⊆ G.neighborFinset x := by
    intro u hu
    rw [mem_neighborFinset]
    rcases mem_insert.mp hu with rfl | h'
    · exact hxy
    · exact ((ha u).mp h').1
  have ny : y ∉ A := fun ht => (((ha y).mp ht).2).ne rfl
  have hc := card_le_card hs
  rw [card_insert_of_notMem ny, card_neighborFinset_eq_degree] at hc
  have hd := (G.degree_le_maxDegree x).trans h
  rw [card_sdiff_of_subset hs, card_insert_of_notMem ny, card_neighborFinset_eq_degree]
  omega

/-- Estimate at a merged center. The old edge to q pays for at most one
transferred edge. This can be used in either order on the old centers. -/
lemma merged_count (p q w : Fin n) (hpq : G.Adj p q)
    (hp : ∀ z, z ∈ A ↔ G.Adj p z ∧ G.Adj q z)
    (hq : (G.neighborFinset q \ insert p A).card ≤ 1)
    (ht : ∀ z, K.Adj w z → z ≠ p ∧ (G.Adj p z ∨ G.Adj q z))
    (s t : Finset (Fin n)) (hst : s ⊆ t) (hqt : q ∈ t) (hwq : ¬ K.Adj w q) :
    (s.filter (K.Adj w)).card ≤ (t.filter (G.Adj p)).card := by
  have sub : s.filter (K.Adj w) ⊆
      ((t.filter (G.Adj p)).erase q ∪ (G.neighborFinset q \ insert p A)) := by
    intro z hz
    obtain ⟨hzs,hz⟩ := mem_filter.mp hz
    obtain ⟨hne,hz'⟩ := ht z hz
    by_cases h : G.Adj p z
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => hwq (e ▸ hz),
        mem_filter.mpr ⟨hst hzs,h⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(by rw [mem_neighborFinset]; exact hz'.resolve_left h),
        fun hh => h (((hp z).mp ((mem_insert.mp hh).resolve_left hne)).1)⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  have hc := card_erase_add_one (mem_filter.mpr ⟨hqt,hpq⟩ : q ∈ t.filter (G.Adj p))
  omega

/-- The other vertices trade at most two old incidences for triangle edges. -/
lemma other_count (u : Fin n) (hu : u ≠ x) (hxy : x ≠ y)
    (ha : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z)
    (ht : ∀ z, z ∈ T → z = x ∨ z ∈ A) (hc : T.card = 3)
    (he : ∀ z, K.Adj u z → z ≠ y ∧
      ((z ≠ x ∧ G.Adj u z) ∨ (u ∈ T ∧ z ∈ T) ∨ (z = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))))
    (s t : Finset (Fin n)) (hst : s ⊆ t) (hxt : x ∈ t) (hyt : y ∈ t) :
    (s.filter (K.Adj u)).card ≤ (t.filter (G.Adj u)).card := by
  let B := t.filter (G.Adj u)
  by_cases hut : u ∈ T
  · obtain ⟨hx,hy⟩ := (ha u).mp ((ht u hut).resolve_left hu)
    have sub : s.filter (K.Adj u) ⊆ ((B.erase x).erase y ∪ T.erase u) := by
      intro z hz
      obtain ⟨hzs,hz⟩ := mem_filter.mp hz
      obtain ⟨zy,h⟩ := he z hz
      rcases h with ⟨zx,uz⟩ | ⟨_,zt⟩ | ⟨rfl,hxt',_⟩
      · exact mem_union_left _ (mem_erase.mpr ⟨zy,mem_erase.mpr
          ⟨zx,mem_filter.mpr ⟨hst hzs,uz⟩⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hz.ne',zt⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hu.symm, hxt'⟩)
    have hh := (card_le_card sub).trans (card_union_le _ _)
    have h1 := card_erase_add_one (mem_filter.mpr ⟨hxt,hx.symm⟩ : x ∈ B)
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hxy.symm,
      mem_filter.mpr ⟨hyt,hy.symm⟩⟩ : y ∈ B.erase x)
    have h3 := card_erase_add_one hut
    dsimp only [B] at *
    omega
  by_cases hy : G.Adj y u
  · have sub : s.filter (K.Adj u) ⊆ B.erase y ∪ ({x} : Finset (Fin n)) := by
      intro z hz
      obtain ⟨hzs,hz⟩ := mem_filter.mp hz
      obtain ⟨zy,h⟩ := he z hz
      rcases h with ⟨_,uz⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · exact mem_union_left _ (mem_erase.mpr ⟨zy,mem_filter.mpr ⟨hst hzs,uz⟩⟩)
      · exact (hut h).elim
      · exact mem_union_right _ (mem_singleton.mpr h)
    have hh := (card_le_card sub).trans (card_union_le _ _)
    rw [card_singleton] at hh
    have he' := card_erase_add_one (mem_filter.mpr ⟨hyt,hy.symm⟩ : y ∈ B)
    dsimp only [B] at *
    omega
  apply card_le_card
  intro z hz
  obtain ⟨hzs,hz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hst hzs,?_⟩
  rcases (he z hz).2 with ⟨_,h⟩ | ⟨h,_⟩ | ⟨rfl,_,h⟩
  · exact h
  · exact (hut h).elim
  · exact (h.resolve_right hy).symm

/-- A comparison valid on every vertex set. -/
lemma compare_counts (h : G.maxDegree ≤ 4) (hxy : G.Adj x y)
    (ha : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) (h2 : 2 ≤ A.card)
    (ht : ∀ z, z ∈ T → z = x ∨ z ∈ A) (hc : T.card = 3)
    (he : ∀ u v, K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))))
    (s t : Finset (Fin n)) (hst : s ⊆ t) (hxt : x ∈ t) (hyt : y ∈ t) :
    (∀ u, (s.filter (K.Adj u)).card ≤ (t.filter (G.Adj u)).card) ∧
    (s.filter (K.Adj x)).card ≤ (t.filter (G.Adj y)).card := by
  have hp : ∀ z, K.Adj x z → z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z) := by
    intro z hz
    obtain ⟨hzx,_,hzy,H⟩ := (he x z).mp hz
    refine ⟨hzx.symm,hzy,?_⟩
    rcases H with ⟨hh,_⟩ | ⟨_,hzt⟩ | ⟨_,_,h'⟩ | ⟨hh,_⟩
    · exact (hh rfl).elim
    · exact Or.inl ((ha z).mp ((ht z hzt).resolve_left hzx.symm)).1
    · exact h'
    · exact (hzx hh.symm).elim
  have hyx : ∀ z, z ∈ A ↔ G.Adj y z ∧ G.Adj x z := fun z => (ha z).trans and_comm
  constructor
  · intro u
    by_cases hu : u = x
    · subst u
      exact merged_count x y x hxy ha (spare_edges h hxy.symm hyx h2).2
        (fun z hz => ⟨(hp z hz).1,(hp z hz).2.2⟩) s t hst hyt
        (fun hz => (hp y hz).2.1 rfl)
    apply other_count u hu hxy.ne ha ht hc _ s t hst hxt hyt
    intro z hz
    obtain ⟨_,_,hzy,H⟩ := (he u z).mp hz
    refine ⟨hzy,?_⟩
    rcases H with ⟨_,h'⟩ | h' | ⟨e,_⟩ | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact (hu e).elim
    · exact Or.inr (Or.inr h')
  · exact merged_count y x x hxy.symm hyx (spare_edges h hxy ha h2).2
      (fun z hz => ⟨(hp z hz).2.1,(hp z hz).2.2.symm⟩) s t hst hxt (fun hz => hz.ne rfl)

/-- If a set uses a new edge, restore both old centers when applying degeneracy.
If the restored witness is y, either x is present or a new common-neighbor
edge supplies the other two neighbors of y. -/
lemma degenerate_replacement (hd : IsDegenerate G 2) (hxy : G.Adj x y)
    (ha : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z)
    (hf : ∀ u v, K.Adj u v → ¬ G.Adj u v → u = x ∨ v = x ∨ (u ∈ A ∧ v ∈ A))
    (cmp : ∀ s t : Finset (Fin n), s ⊆ t → x ∈ t → y ∈ t →
      (∀ u, (s.filter (K.Adj u)).card ≤ (t.filter (G.Adj u)).card) ∧
      (s.filter (K.Adj x)).card ≤ (t.filter (G.Adj y)).card) :
    IsDegenerate K 2 := by
  intro s hs
  by_cases hnew : ∃ u ∈ s, ∃ v ∈ s, K.Adj u v ∧ ¬ G.Adj u v
  · obtain ⟨a,has,b,hbs,hab,hn⟩ := hnew
    let t := insert x (insert y s)
    have hx : x ∈ t := mem_insert_self _ _
    have hy : y ∈ t := mem_insert_of_mem (mem_insert_self _ _)
    have hst : s ⊆ t := fun _ hz => mem_insert_of_mem (mem_insert_of_mem hz)
    obtain ⟨z,hz,hc⟩ := hd t ⟨x,hx⟩
    obtain ⟨leq,ley⟩ := cmp s t hst hx hy
    by_cases hzs : z ∈ s
    · exact ⟨z,hzs,(leq z).trans hc⟩
    have hzc : z = x ∨ z = y := by
      simpa [t,hzs] using hz
    by_cases hxs : x ∈ s
    · refine ⟨x,hxs,?_⟩
      rcases hzc with rfl | rfl
      · exact (leq _).trans hc
      · exact ley.trans hc
    obtain ⟨haa,hba⟩ := ((hf a b hab hn).resolve_left
      (fun e => hxs (e ▸ has))).resolve_left (fun e => hxs (e ▸ hbs))
    have high (p q : Fin n) (hpq : G.Adj p q) (hap : G.Adj p a) (hbp : G.Adj p b)
        (haq : G.Adj q a) (hbq : G.Adj q b) (hqt : q ∈ t) :
        2 < (t.filter (G.Adj p)).card :=
      two_lt_card.mpr ⟨q,mem_filter.mpr ⟨hqt,hpq⟩,a,mem_filter.mpr ⟨hst has,hap⟩,
        b,mem_filter.mpr ⟨hst hbs,hbp⟩,haq.ne,hbq.ne,hab.ne⟩
    obtain ⟨hxa,hya⟩ := (ha a).mp haa
    obtain ⟨hxb,hyb⟩ := (ha b).mp hba
    exfalso
    apply Nat.not_lt_of_ge hc
    rcases hzc with rfl | rfl
    · exact high _ _ hxy hxa hxb hya hyb hy
    · exact high _ _ hxy.symm hya hyb hxa hxb hx
  · obtain ⟨u,hu,hc⟩ := hd s hs
    refine ⟨u,hu,le_trans (card_le_card ?_) hc⟩
    intro v hv
    obtain ⟨hvs,huv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvs,Classical.byContradiction fun hn => hnew ⟨u,hu,v,hvs,huv,hn⟩⟩
lemma peel_sum (s : Finset (Fin n)) (u : Fin n) (hu : u ∉ s) :
    ∑ v ∈ insert u s, ((insert u s).filter (G.Adj v)).card =
    (∑ v ∈ s, (s.filter (G.Adj v)).card) + 2 * (s.filter (G.Adj u)).card := by
  have eqn (v : Fin n) :
      ((insert u s).filter (G.Adj v)).card =
        (s.filter (G.Adj v)).card + if G.Adj u v then 1 else 0 := by
    by_cases hv : G.Adj u v
    · rw [filter_insert, if_pos hv.symm, card_insert_of_notMem, if_pos hv]
      simp [hu]
    · have hv' : ¬ G.Adj v u := fun h => hv h.symm
      simp [filter_insert,hv,hv']
  simp_rw [eqn]
  rw [sum_insert hu, sum_add_distrib, sum_boole]
  simp
  rw [two_mul]
  ac_rfl

lemma four (h : ∀ x y a b, G.Adj x y → G.Adj x a → G.Adj y a →
      G.Adj x b → G.Adj y b → a = b)
    (s : Finset (Fin n)) (hs : s.card = 4) :
    ∑ u ∈ s, (s.filter (G.Adj u)).card ≤ 8 := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp hs
  have h1 := h a b c d
  have h2 := h a c b d
  have h3 := h a d b c
  have h4 := h b c a d
  have h5 := h b d a c
  have h6 := h c d a b
  simp only [G.adj_comm b a, G.adj_comm c a,
    G.adj_comm d a, G.adj_comm c b,
    G.adj_comm d b, G.adj_comm d c] at h2 h3 h4 h5 h6
  rw [peel_sum _ _ (by simp [ab,ac,ad]), peel_sum _ _ (by simp [bc,bd]),
    peel_sum _ _ (by simp [cd])]
  simp [card_filter,-sum_boole,bc,bd,cd]
  grind

lemma sparse (hd : IsDegenerate G 2)
    (h : ∀ x y a b, G.Adj x y → G.Adj x a → G.Adj y a →
      G.Adj x b → G.Adj y b → a = b)
    (s : Finset (Fin n)) (hs : 4 ≤ s.card) :
    ∑ u ∈ s, (s.filter (G.Adj u)).card ≤ 4 * s.card - 8 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h4 : s.card = 4
    · simpa only [h4] using four h s h4
    obtain ⟨u,hu,hc⟩ := hd s (card_pos.mp (by omega))
    have hlt := erase_ssubset hu
    have hsize := card_erase_add_one hu
    have step := ih (s.erase u) hlt (by omega)
    have he := peel_sum (G := G) (s.erase u) u (notMem_erase u s)
    rw [insert_erase hu] at he
    have hle := (card_le_card (filter_subset_filter (G.Adj u) (erase_subset u s))).trans hc
    omega

theorem descend (lift : H1) (core : H2) (m : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∑ u, G.degree u = m → IsDegenerate G 2 → G.maxDegree ≤ 4 →
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G _ hm hd h
    by_cases hs : ∀ x y a b, G.Adj x y → G.Adj x a → G.Adj y a →
        G.Adj x b → G.Adj y b → a = b
    · exact core n G hd h hs (sparse hd hs)
    push Not at hs
    obtain ⟨x,y,a,b,hxy,hxa,hya,hxb,hyb,hab⟩ := hs
    let A := G.neighborFinset x ∩ G.neighborFinset y
    have ha (z : Fin n) : z ∈ A ↔ G.Adj x z ∧ G.Adj y z := by
      simp only [A,mem_inter,mem_neighborFinset]
    have h2 : 2 ≤ A.card := one_lt_card.mpr ⟨a,(ha a).mpr ⟨hxa,hya⟩,
      b,(ha b).mpr ⟨hxb,hyb⟩,hab⟩
    have h3 := (spare_edges h hxy ha h2).1
    let T := if A.card = 2 then insert x A else A
    have ht (z) (hz : z ∈ T) : z = x ∨ z ∈ A := by
      unfold T at hz
      split at hz
      · exact mem_insert.mp hz
      · exact Or.inr hz
    have hc : T.card = 3 := by
      have hn : x ∉ A := fun hx => ((ha x).mp hx).1.ne rfl
      unfold T
      split
      · rw [card_insert_of_notMem hn]
        omega
      · omega
    let R (u v : Fin n) : Prop :=
      u ≠ y ∧ v ≠ y ∧ ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u)))
    let K := SimpleGraph.fromRel R
    let _ : DecidableRel K.Adj := Classical.decRel _
    have he (u v) : K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
        ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
         (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
         (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))) := by
      rw [show K = SimpleGraph.fromRel R from rfl, fromRel_adj]
      change (u ≠ v ∧ (R u v ∨ R v u)) ↔ u ≠ v ∧ R u v
      refine and_congr_right fun _ => or_iff_left_of_imp ?_
      rintro ⟨vy,uy,H⟩
      refine ⟨uy,vy,?_⟩
      rcases H with ⟨vx,ux,hvu⟩ | ⟨vt,ut⟩ | h' | h'
      · exact Or.inl ⟨ux,vx,hvu.symm⟩
      · exact Or.inr (Or.inl ⟨ut,vt⟩)
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h'))
    have cmp := compare_counts h hxy ha h2 ht hc he
    have kd : IsDegenerate K 2 := by
      apply degenerate_replacement hd hxy ha _ cmp
      intro u v huv hn
      rcases ((he u v).mp huv).2.2.2 with ⟨_,_,hadj⟩ | ⟨hu,hv⟩ | ⟨ux,_⟩ | ⟨vx,_⟩
      · exact (hn hadj).elim
      · rcases ht u hu with ux | ua
        · exact Or.inl ux
        · rcases ht v hv with vx | va
          · exact Or.inr (Or.inl vx)
          · exact Or.inr (Or.inr ⟨ua,va⟩)
      · exact Or.inl ux
      · exact Or.inr (Or.inl vx)
    have hle (u : Fin n) : K.degree u ≤ G.degree u := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        neighborFinset_eq_filter, neighborFinset_eq_filter]
      exact (cmp univ univ (Subset.refl _) (mem_univ _) (mem_univ _)).1 u
    have hk := K.maxDegree_le_of_forall_degree_le 4
      (fun u => (hle u).trans ((G.degree_le_maxDegree u).trans h))
    have hlt : ∑ u, K.degree u < m := by
      rw [← hm]
      have hy0 : K.degree y = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_neighborFinset] at hz
        exact ((he y z).mp hz).2.1 rfl
      exact sum_lt_sum (fun u _ => hle u) ⟨y,mem_univ _,hy0.symm ▸
        (G.degree_pos_iff_exists_adj y).mpr ⟨x,hxy.symm⟩⟩
    exact lift n G x y A T K hd h hxy ha h2 h3 rfl he (ih _ hlt K rfl kd hk)

-- The lower bound and infimum calculation are from @7fff-zip.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2007.06066.R1.lean (via LTS Wiki)
theorem degree_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

theorem colorClass_fin_one {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 1) :
    colorClass G c 0 = G := by
  ext x y
  simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨⟨h, _⟩, _⟩
    exact h
  · intro h
    exact ⟨⟨h, Subsingleton.elim _ _⟩, h.ne⟩

/-- A graph of maximum degree at least 3 has no linear coloring with fewer than 2 colors. -/
theorem two_le_of_isLinearColoring {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : 3 ≤ G.maxDegree) (c : Sym2 (Fin n) → Fin k) (hc : IsLinearColoring G c) : 2 ≤ k := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : G.maxDegree ≤ 0 := G.maxDegree_le_of_forall_degree_le 0 (fun v => v.elim0)
      omega
    · exact hpos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain _ | _ | k := k
  · exact (c s(⟨0, hn⟩, ⟨0, hn⟩)).elim0
  · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have h2 := (hc 0).2 w
    rw [colorClass_fin_one, ← degree_eq_ncard, ← hw] at h2
    omega
  · omega

/-- From a 2-linear coloring to the value of the arboricity. -/
theorem linearArboricity_eq_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : 3 ≤ G.maxDegree) (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
    linearArboricity G = 2 := by
  unfold linearArboricity
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · exact ⟨c, hc⟩
  · exact ⟨2, c, hc⟩
  · rintro k ⟨c', hc'⟩
    exact two_le_of_isLinearColoring G hmax c' hc'

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_06066.main := by
  intro h1 h2 n G _ hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  obtain ⟨c,hc⟩ := descend h1 h2 _ G rfl hd (by omega)
  exact linearArboricity_eq_two G (by omega) c hc

end OMA.R_arxiv_2007_06066_R3
