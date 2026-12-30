import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-
Lift a dyadic cycle from a 4-regular graph on one third as many vertices.

Every cubic vertex in this case has two neighbours of degree four. Treat it as
an edge between these neighbours, following Ducoffe and Dumitru, Lemma 3.5
(https://arxiv.org/abs/2609.28594), and jul059's 26 July 2026 comment
(https://www.erdosproblems.com/forum/thread/64). There is no minimality
hypothesis in this step. We must still get a cycle in the smaller graph.

A 4-cycle would lift to a forbidden 8-cycle, and an 8-cycle would suffice.
In their absence, count non-backtracking four-step walks. If there are no
triangles, every vertex together with its four-step endpoints accounts for
at least 51 vertices. In a bipartite graph these all have the same colour,
so at least 102 vertices would be needed. The smaller graph has at most 100.

Only two nonbipartite cases remain, separated by the presence of a triangle.
The only possible dyadic cycle lengths still needed are 16, 32 and 64.
-/

-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @dotneet

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos64.erdos_64.R3.H1.R2.lean#L702-L713 (via LTS Wiki)
private theorem squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c,?_,rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl,Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff,yp.ne.symm,pq,xp.ne.symm,yq.ne,xy.symm,xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

private lemma shortSquare {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  obtain ⟨p, hp, hl⟩ := squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.lean#L76-L99 (via LTS Wiki)
private theorem eightOfTrace {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i+1)))
    (turn : ∀ i, v i ≠ v (i+2))
    (parity : ∀ i j, v i = v j → i.val % 2 = j.val % 2) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  by_cases inj : Function.Injective v
  · have numerical : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → j = i+1 ∨ i = j+1 := by decide
    let hom : cycleGraph 8 →g G := ⟨v, fun {i j} h => by
      rcases numerical i j h with hj|hi
      · exact hj ▸ edge i
      · exact hi ▸ (edge j).symm⟩
    exact .inr ⟨hom.toCopy inj⟩
  · obtain ⟨i,j,hit,ij⟩ := Function.not_injective_iff.mp inj
    have near : ∀ k m : Fin 8, k.val % 2 = m.val % 2 → k ≠ m →
        m = k+2 ∨ k = m+2 ∨ m = k+4 := by decide
    rcases near i j (parity i j hit) ij with e|e|e
    · exact (turn i (e ▸ hit)).elim
    · exact (turn j (e ▸ hit.symm)).elim
    have opp : v (i+4) = v i := e ▸ hit.symm
    have hops : ∀ k : Fin 8,
        (k+1)+1=k+2 ∧ (k+2)+1=k+3 ∧ (k+3)+1=k+4 ∧ (k+1)+2=k+3 := by decide
    obtain ⟨h1,h2,h3,h4⟩ := hops i
    exact .inl (shortSquare (edge i) (h1 ▸ edge (i+1)) (h2 ▸ edge (i+2))
      (opp ▸ h3 ▸ edge (i+3)) (turn i) (h4 ▸ turn (i+1)))

-- In a triangle-free graph a closed eight-step walk never identifies
-- positions of opposite parity: their cyclic separation would be 1 or 3.
private theorem eightWithoutTriangles {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  apply eightOfTrace v edge turn
  have three (i : Fin 8) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 8, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1)
    have e' := edge (i + 2)
    rw [s] at e
    rw [t] at e'
    intro h
    rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  have odd : ∀ i j : Fin 8, i.val % 2 ≠ j.val % 2 →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 3 ∨ i = j + 3 := by decide
  intro i j eq
  by_contra h
  rcases odd i j h with e | e | e | e
  · exact (edge i).ne (e ▸ eq)
  · exact (edge j).ne (e ▸ eq.symm)
  · exact three i (e ▸ eq)
  · exact three j (e ▸ eq.symm)

section Counting

variable {V : Type} {M : SimpleGraph V}

private lemma noTrace
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) {a b c d e f g h : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (gh : M.Adj g h) (ha : M.Adj h a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fh : f ≠ h) (ga : g ≠ a) (hb : h ≠ b) : False := by
  let v : Fin 8 → V := ![a, b, c, d, e, f, g, h]
  have step : ∀ i, M.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact gh
    · exact ha
  have turn : ∀ i, v i ≠ v (i + 2) := by
    intro i
    fin_cases i
    · exact ac
    · exact bd
    · exact ce
    · exact df
    · exact eg
    · exact fh
    · exact ga
    · exact hb
  exact (eightWithoutTriangles v step turn tri).elim no4 no8

private lemma apart (no4 : ¬ cycleGraph 4 ⊑ M) {x p q a b : V}
    (xp : M.Adj x p) (xq : M.Adj x q) (pa : M.Adj p a) (qb : M.Adj q b)
    (pq : p ≠ q) (ax : a ≠ x) : a ≠ b := by
  rintro rfl
  exact no4 (shortSquare xp pa qb.symm xq.symm ax.symm pq)

variable [Fintype V] [DecidableRel M.Adj]

/-- For fixed start x there is at most one endpoint with three distinct first
steps leading to it by non-backtracking walks of length three. -/
private lemma tripleUnique (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x y w : V} {S T : Finset V} (hs : 3 ≤ S.card) (ht : 3 ≤ T.card)
    (s : ∀ p ∈ S, M.Adj x p ∧ p ≠ y ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z y)
    (t : ∀ p ∈ T, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w) : y = w := by
  by_contra yw
  have union : (S ∪ T).card ≤ 4 := by
    rw [← reg x, ← card_neighborFinset_eq_degree]
    apply card_le_card
    intro p hp
    apply (M.mem_neighborFinset _ _).mpr
    exact (mem_union.mp hp).elim (fun a => (s _ a).1) (fun a => (t _ a).1)
  have inter : 1 < (S ∩ T).card := by
    have := card_union_add_card_inter S T
    omega
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp inter
  obtain ⟨sp, tp⟩ := mem_inter.mp hp
  obtain ⟨sq, tq⟩ := mem_inter.mp hq
  -- A common second step on one shared branch gives an 8-cycle
  -- after choosing distinct other first steps from the two sets.
  have diff {i j a : V} (si : i ∈ S) (tj : j ∈ T) (ij : i ≠ j)
      (ax : a ≠ x) (ia : M.Adj i a) (ay : M.Adj a y) (aw : M.Adj a w) : False := by
    have enough : 1 < (S.erase i).card := by rw [card_erase_of_mem si]; omega
    obtain ⟨k, hk, kj⟩ := exists_mem_ne enough j
    obtain ⟨ki, sk⟩ := mem_erase.mp hk
    obtain ⟨xk, ky, b, bx, kb, by'⟩ := s k sk
    obtain ⟨xj, jw, c, cx, jc, cw⟩ := t j tj
    exact noTrace tri no4 no8 xk kb by' ay.symm aw cw.symm jc.symm xj.symm
      bx.symm ky (apart no4 xk (s _ si).1 kb ia ki bx) yw
      (apart no4 (s _ si).1 xj ia jc ij ax) jw.symm cx kj.symm
  obtain ⟨xp, py, a, ax, pa, ay⟩ := s p sp
  obtain ⟨_, pw, b, bx, pb, bw⟩ := t p tp
  obtain ⟨xq, qy, c, cx, qc, cy⟩ := s q sq
  obtain ⟨_, qw, d, dx, qd, dw⟩ := t q tq
  have ab : a ≠ b := fun e => diff sp tq pq ax pa ay (e.symm ▸ bw)
  have cd : c ≠ d := fun e => diff sq tp pq.symm cx qc cy (e.symm ▸ dw)
  exact noTrace tri no4 no8 ay.symm pa.symm pb bw dw.symm qd.symm qc cy
    py.symm ab pw (apart no4 xp xq pb qd pq bx) qw.symm cd.symm qy
    (apart no4 xq xp qc pa pq.symm cx)

/-- The first and last intermediates of two such routes agree at one end,
or the routes concatenate to a forbidden trace. Thus all routes share a first or a last intermediate vertex. -/
private lemma crowded (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (E : V → Finset V)
    (put : ∀ {x y : V} (S : Finset V), 3 ≤ S.card →
      (∀ p ∈ S, M.Adj x p ∧ p ≠ y ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z y) → y ∈ E x)
    (x y : V) (S : Finset V) (hs : 3 ≤ S.card)
    (routes : ∀ z ∈ S, ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
      x ≠ z ∧ p ≠ q ∧ z ≠ y) :
    S.card ≤ 3 ∧
      y ∈ (M.neighborFinset x).biUnion E ∪ (E x).biUnion (fun v => M.neighborFinset v) := by
  let _ : Nonempty V := ⟨x⟩
  choose! p q h using routes
  have agree (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) :
      p a = p b ∨ q a = q b := by
    by_contra! bad
    obtain ⟨xp, pa, aq, qy, xa, pq, ay⟩ := h a ha
    obtain ⟨xr, rb, bs, sy, xb, rs, by'⟩ := h b hb
    exact noTrace tri no4 no8 xp pa aq qy sy.symm bs.symm rb.symm xr.symm
      xa pq ay bad.2 by'.symm rs.symm xb.symm bad.1.symm
  have cap {a b : V} (ab : M.Adj a b)
      (sub : ∀ z ∈ S, z ≠ b ∧ M.Adj a z) : S.card ≤ 3 := by
    have incl : S ⊆ (M.neighborFinset a).erase b := fun z hz =>
      mem_erase.mpr ⟨(sub z hz).1, (M.mem_neighborFinset _ _).mpr (sub z hz).2⟩
    have m := card_le_card incl
    rwa [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr ab),
      card_neighborFinset_eq_degree, reg a] at m
  by_cases hp : ∀ z ∈ S, ∀ w ∈ S, p z = p w
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have xp := (h a ha).1
    have left (z : V) (hz : z ∈ S) : z ≠ x ∧ M.Adj (p a) z := by
      obtain ⟨_, pz, _, _, xz, _, _⟩ := h z hz
      exact ⟨xz.symm, hp z hz a ha ▸ pz⟩
    refine ⟨cap xp.symm left, mem_union.mpr (.inl (mem_biUnion.mpr
      ⟨p a, (M.mem_neighborFinset _ _).mpr xp, put S hs ?_⟩))⟩
    intro z hz
    obtain ⟨_, _, zq, qy, _, pq, zy⟩ := h z hz
    exact ⟨(left z hz).2, zy, q z, ((hp z hz a ha) ▸ pq : p a ≠ q z).symm, zq, qy⟩
  · push Not at hp
    obtain ⟨a, ha, b, hb, hp⟩ := hp
    have qab := (agree a ha b hb).resolve_left hp
    have const (z : V) (hz : z ∈ S) : q z = q a := by
      rcases agree z hz a ha with hza | hza
      · exact ((agree z hz b hb).resolve_left (fun hzb => hp (hza.symm.trans hzb))).trans qab.symm
      · exact hza
    have right (z : V) (hz : z ∈ S) : z ≠ y ∧ M.Adj (q a) z := by
      obtain ⟨_, _, zq, _, _, _, zy⟩ := h z hz
      exact ⟨zy, const z hz ▸ zq.symm⟩
    have qy := (h a ha).2.2.2.1
    have inj : Set.InjOn p S := by
      intro z hz w hw eq
      obtain ⟨_, pz, _, _, _, pq, _⟩ := h z hz
      have pw := (h w hw).2.1
      rw [← eq] at pw
      rw [const z hz] at pq
      by_contra zw
      exact no4 (shortSquare pz (right z hz).2.symm (right w hw).2 pw.symm pq zw)
    refine ⟨cap qy right, mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨q a, put (S.image p) (by rwa [card_image_of_injOn inj]) ?_,
        (M.mem_neighborFinset _ _).mpr qy⟩))⟩
    intro r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    obtain ⟨xp, pz, _, _, xz, pq, _⟩ := h z hz
    rw [const z hz] at pq
    exact ⟨xp, pq, z, xz.symm, pz, (right z hz).2.symm⟩

/-- A prescribed set of first steps has three distinct continuations per branch. -/
private lemma branches (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    (v : V) (I : Finset V) (sub : I ⊆ M.neighborFinset v) :
    ∃ T : Finset V, T.card = I.card * 3 ∧
      ∀ z ∈ T, z ≠ v ∧ ∃ y ∈ I, M.Adj y z := by
  let next (y : V) := (M.neighborFinset y).erase v
  have d : (I : Set V).PairwiseDisjoint next := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hxz hyz => ?_
    obtain ⟨hzv, hxz⟩ := mem_erase.mp hxz
    have hyz := (mem_erase.mp hyz).2
    exact apart no4 ((M.mem_neighborFinset v x).mp (sub hx))
      ((M.mem_neighborFinset v y).mp (sub hy))
      ((M.mem_neighborFinset x z).mp hxz) ((M.mem_neighborFinset y z).mp hyz) hxy hzv rfl
  have size : ∀ y ∈ I, (next y).card = 3 := by
    intro y hy
    have hv := (M.mem_neighborFinset y v).mpr ((M.mem_neighborFinset v y).mp (sub hy)).symm
    rw [show next y = _ from rfl, card_erase_of_mem hv, card_neighborFinset_eq_degree, reg y]
  refine ⟨I.biUnion next, ?_, ?_⟩
  · rw [card_biUnion d, sum_const_nat size]
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
    obtain ⟨hne, hyz⟩ := mem_erase.mp hyz
    exact ⟨hne, y, hy, (M.mem_neighborFinset y z).mp hyz⟩

/-- The exceptional endpoints come from at most one triple endpoint for
each of the four initial neighbours, or from the four neighbours of the
unique possible triple endpoint of x. -/
private lemma fewCrowded (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    ∃ U : Finset V, U.card ≤ 8 ∧ ∀ (y : V) (S : Finset V),
      (∀ z ∈ S, ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
        x ≠ z ∧ p ≠ q ∧ z ≠ y) →
      S.card ≤ 2 + (if y ∈ U then 1 else 0) := by
  let E (a : V) := univ.filter fun b =>
    ∃ T : Finset V, 3 ≤ T.card ∧
      ∀ p ∈ T, M.Adj a p ∧ p ≠ b ∧ ∃ z, z ≠ a ∧ M.Adj p z ∧ M.Adj z b
  have one (a : V) : (E a).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro b hb c hc
    obtain ⟨S, hs, s⟩ := (mem_filter.mp hb).2
    obtain ⟨T, ht, t⟩ := (mem_filter.mp hc).2
    exact tripleUnique reg tri no4 no8 hs ht s t
  have bound : ((M.neighborFinset x).biUnion E).card ≤ 4 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ M.neighborFinset x, (1 : ℕ) := sum_le_sum (fun a _ => one a)
      _ = 4 := by simp [reg x]
  have bound' : ((E x).biUnion (fun v => M.neighborFinset v)).card ≤ 4 := by
    refine card_biUnion_le.trans ?_
    rw [sum_const_nat (m := 4) (fun a _ => (M.card_neighborFinset_eq_degree a).trans (reg a))]
    have := one x
    omega
  refine ⟨(M.neighborFinset x).biUnion E ∪ (E x).biUnion (fun v => M.neighborFinset v),
    (card_union_le _ _).trans (by omega), ?_⟩
  intro y S paths
  by_cases hs : 3 ≤ S.card
  · obtain ⟨small, member⟩ := crowded reg tri no4 no8 E
      (fun _ h s => mem_filter.mpr ⟨mem_univ _, _, h, s⟩) x y S hs paths
    rw [if_pos member]
    exact small
  · omega

/-- There are 4·3·3·3 = 108 non-backtracking four-step walks from x.
Each other reachable endpoint is reached at most twice except for at most
eight vertices reached three times. A set containing x and all four-step
endpoints therefore has at least 51 vertices. -/
private lemma reachFour (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V)
    (B : Finset V) (hx : x ∈ B)
    (inside : ∀ p z q y, M.Adj x p → M.Adj p z → M.Adj z q → M.Adj q y → y ∈ B) :
    51 ≤ B.card := by
  let T := B.erase x
  let route (z y : V) := ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
    x ≠ z ∧ p ≠ q ∧ z ≠ y
  obtain ⟨S, hs, starts⟩ := branches reg no4 x (M.neighborFinset x) (by rfl)
  rw [card_neighborFinset_eq_degree, reg x] at hs
  have many (z : V) (hz : z ∈ S) : 9 ≤ (T.bipartiteAbove route z).card := by
    obtain ⟨zx, p, hp, pz⟩ := starts z hz
    have xp := (M.mem_neighborFinset _ _).mp hp
    have hpz := (M.mem_neighborFinset z p).mpr pz.symm
    obtain ⟨Y, hy, finish⟩ := branches reg no4 z ((M.neighborFinset z).erase p)
      (erase_subset _ _)
    rw [card_erase_of_mem hpz, card_neighborFinset_eq_degree, reg z] at hy
    refine le_trans hy.ge (card_le_card ?_)
    intro y h
    obtain ⟨yz, q, hq, qy⟩ := finish y h
    obtain ⟨qp, hq⟩ := mem_erase.mp hq
    have zq := (M.mem_neighborFinset _ _).mp hq
    have yx := apart no4 zq pz.symm qy xp.symm qp yz
    exact mem_filter.mpr
      ⟨mem_erase.mpr ⟨yx, inside p z q y xp pz zq qy⟩,
       p, q, xp, pz, zq, qy, zx.symm, qp.symm, yz.symm⟩
  obtain ⟨U, hu, cap⟩ := fewCrowded reg tri no4 no8 x
  have count : 108 ≤ T.card * 2 + 8 := by
    calc
      108 = ∑ _ ∈ S, (9 : ℕ) := by simp [hs]
      _ ≤ ∑ z ∈ S, (T.bipartiteAbove route z).card := sum_le_sum many
      _ = ∑ y ∈ T, (S.bipartiteBelow route y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow route
      _ ≤ ∑ y ∈ T, (2 + (if y ∈ U then 1 else 0) : ℕ) := by
        apply sum_le_sum
        intro y _
        exact cap y _ fun _ hz => (mem_filter.mp hz).2
      _ ≤ T.card * 2 + 8 := by
        rw [sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl), ← card_filter]
        exact Nat.add_le_add_left ((card_le_card (show T.filter (fun y => y ∈ U) ⊆ U
          from fun _ h => (mem_filter.mp h).2)).trans hu) _
  have ht : T.card = B.card - 1 := card_erase_of_mem hx
  omega

private lemma bipartiteCycle (reg : M.IsRegularOfDegree 4) (col : M.Coloring (Fin 2))
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) (small : Fintype.card V ≤ 100) :
    cycleGraph 8 ⊑ M := by
  by_contra no8
  obtain ⟨y, xy⟩ := (M.degree_pos_iff_exists_adj x).mp (by rw [reg x]; decide)
  let A := univ.filter fun z => col z = col x
  let B := univ.filter fun z => col z = col y
  have d : Disjoint A B := disjoint_left.mpr fun z ha hb =>
    col.valid xy ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a := by
    intro a b c ab bc ca
    have := col.valid ab
    have := col.valid bc
    have := col.valid ca
    omega
  have side (v : V) : 51 ≤ (univ.filter fun z => col z = col v).card := by
    refine reachFour reg tri no4 no8 v _ (mem_filter.mpr ⟨mem_univ _, rfl⟩) ?_
    intro p z q w vp pz zq qw
    have := col.valid vp
    have := col.valid pz
    have := col.valid zq
    have := col.valid qw
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have a : 51 ≤ A.card := side x
  have b : 51 ≤ B.card := side y
  have h := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint d] at h
  omega

end Counting

private lemma cycAdj {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
  match m with
  | 0 | 1 => omega
  | m + 2 =>
    rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      Fin.ext_iff, Fin.ext_iff, Fin.val_add, Fin.val_add, Fin.val_one]
    tauto

private lemma cycleOfPeriod {V : Type} (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (p : ℕ → V) (step : ∀ k, G.Adj (p k) (p (k + 1))) (wrap : p m = p 0)
    (inj : ∀ i j, i < m → j < m → p i = p j → i = j) :
    cycleGraph m ⊑ G := by
  have go (i j : Fin m) (h : (i.val + 1) % m = j.val) : G.Adj (p i.val) (p j.val) := by
    by_cases hi : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at h
      rw [← h]
      exact step i.val
    · have hi' : i.val + 1 = m := by omega
      have h0 : j.val = 0 := by rw [← h, hi', Nat.mod_self]
      rw [h0, ← wrap]
      have hs := step i.val
      rw [hi'] at hs
      exact hs
  refine ⟨⟨⟨fun i => p i.val, ?_⟩, fun i j hij => Fin.ext (inj _ _ i.isLt j.isLt hij)⟩⟩
  intro i j hij
  rcases (cycAdj hm i j).mp hij with h | h
  · exact go i j h
  · exact (go j i h).symm

-- Adapted to a general host graph with two high neighbours per cubic vertex.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R2.H1.R1.lean#L56-L114 (via LTS Wiki)
private lemma liftCycle {X V : Type} (M : SimpleGraph X) (G : SimpleGraph V)
    (vertex : X ↪ V) (sep : ∀ x y, ¬ G.Adj (vertex x) (vertex y))
    (covers : ∀ x y, M.Adj x y → ∃ z, G.Adj (vertex x) z ∧ G.Adj (vertex y) z)
    (only : ∀ x y z, x ≠ y → G.Adj (vertex x) z → G.Adj (vertex y) z →
      ∀ w, G.Adj (vertex w) z → w = x ∨ w = y)
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ M) : cycleGraph (2 * n) ⊑ G := by
  obtain ⟨f⟩ := cycle
  let idx (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
  let next (i : Fin n) := idx (i.val + 1)
  have succIdx (k : ℕ) : next (idx k) = idx (k + 1) := by
    apply Fin.ext
    exact Nat.mod_add_mod k n 1
  have edges (i : Fin n) : M.Adj (f i) (f (next i)) :=
    f.toHom.map_adj ((cycAdj (by omega) i (next i)).mpr (.inl rfl))
  choose z hz using fun i => covers _ _ (edges i)
  have inc (i : Fin n) : (next i).val = i.val + 1 ∨ (next i).val = 0 ∧ i.val + 1 = n := by
    by_cases hi : i.val + 1 < n
    · exact .inl (Nat.mod_eq_of_lt hi)
    · have h : i.val + 1 = n := by omega
      exact .inr ⟨by simp [next, idx, h], h⟩
  have notflip (i : Fin n) : next (next i) ≠ i := by
    intro eq
    have ev := congrArg Fin.val eq
    rcases inc i with h | h <;> rcases inc (next i) with t | t <;> omega
  -- A repeated intermediate vertex would use the same consecutive pair in reverse.
  have zi : Function.Injective z := by
    intro i j eq
    have h := hz j
    rw [← eq] at h
    have endpoints := only _ _ _ (edges i).ne (hz i).1 (hz i).2
    rcases endpoints _ h.1 with a | a
    · exact (f.injective a).symm
    rcases endpoints _ h.2 with b | b
    · exact (notflip i ((congrArg next (f.injective a).symm).trans (f.injective b))).elim
    · exact ((edges j).ne (a.trans b.symm)).elim
  let p (k : ℕ) : V := if k % 2 = 0 then vertex (f (idx (k / 2))) else z (idx (k / 2))
  apply cycleOfPeriod G (2 * n) (by omega) p
  · intro k
    by_cases ke : k % 2 = 0
    · have ne : (k + 1) % 2 ≠ 0 := by omega
      simpa [p, ke, ne, show (k + 1) / 2 = k / 2 by omega] using (hz (idx (k / 2))).1
    · have even : (k + 1) % 2 = 0 := by omega
      simpa [p, ke, even, show (k + 1) / 2 = k / 2 + 1 by omega, succIdx] using
        (hz (idx (k / 2))).2.symm
  · simp [p, idx]
  · intro i j hi hj eq
    have half_eq (eq : idx (i / 2) = idx (j / 2)) : i / 2 = j / 2 := by
      simpa [idx, Nat.mod_eq_of_lt (show i / 2 < n by omega),
        Nat.mod_eq_of_lt (show j / 2 < n by omega)] using congrArg Fin.val eq
    have separate (a b : Fin n) : vertex (f a) ≠ z b := by
      intro e
      have adj := (hz b).1
      rw [← e] at adj
      exact sep _ _ adj
    by_cases ei : i % 2 = 0 <;> by_cases ej : j % 2 = 0 <;>
      simp only [p, ei, ej, if_true, if_false] at eq
    · have := half_eq (f.injective (vertex.injective eq))
      omega
    · exact (separate _ _ eq).elim
    · exact (separate _ _ eq.symm).elim
    · have := half_eq (zi eq)
      omega

/-- At a cubic vertex, fixing one high neighbour leaves exactly one other. -/
private lemma otherHigh {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (indep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (one : ∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1)
    (x : {v // G.degree v ≠ 3}) (a : Fin n) (hx : G.Adj x.val a) :
    ∃! y : {v // G.degree v ≠ 3}, x ≠ y ∧ G.Adj y.val a := by
  have ha := (indep hx).resolve_left x.property
  let S := (G.neighborFinset a).filter (fun z => G.degree z ≠ 3)
  have H : S.card = 2 := by
    have h := card_filter_add_card_filter_not (s := G.neighborFinset a) (fun z => G.degree z = 3)
    rw [one a ha, card_neighborFinset_eq_degree, ha] at h
    dsimp [S]
    omega
  have hxS : x.val ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr hx.symm, x.property⟩
  have h : (S.erase x.val).card = 1 := by rw [card_erase_of_mem hxS, H]
  obtain ⟨y, hy⟩ := card_eq_one.mp h
  have hy' : y ∈ S.erase x.val := by rw [hy]; exact mem_singleton_self _
  obtain ⟨hne, hmem⟩ := mem_erase.mp hy'
  obtain ⟨hadj, hdeg⟩ := mem_filter.mp hmem
  refine ⟨⟨y, hdeg⟩, ⟨fun e => hne (congrArg Subtype.val e.symm),
    ((G.mem_neighborFinset a y).mp hadj).symm⟩, ?_⟩
  intro z hz
  apply Subtype.ext
  have hz' : z.val ∈ S.erase x.val := mem_erase.mpr
    ⟨fun e => hz.1 (Subtype.ext e.symm), mem_filter.mpr
      ⟨(G.mem_neighborFinset a _).mpr hz.2.symm, z.property⟩⟩
  exact card_le_one_iff.mp h.le hz' hy'

/-- Each neighbour of a high vertex corresponds to a unique edge of the smaller graph. -/
private theorem contract {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degrees : ∀ x, G.degree x = 3 ∨ G.degree x = 4)
    (indep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (one : ∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    ∃ M : SimpleGraph {v // G.degree v ≠ 3},
      M.IsRegularOfDegree 4 ∧ ∀ m : ℕ, 3 ≤ m → cycleGraph m ⊑ M → cycleGraph (2 * m) ⊑ G := by
  let X := {v // G.degree v ≠ 3}
  let M : SimpleGraph X := {
    Adj := fun x y => x ≠ y ∧ ∃ a, G.Adj x.val a ∧ G.Adj y.val a
    symm := ⟨fun _ _ h => by
      obtain ⟨hne, a, hx, hy⟩ := h
      exact ⟨hne.symm, a, hy, hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  let _ : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨M, ?_, ?_⟩
  · intro x
    have existsPartner (a : Fin n) (ha : a ∈ G.neighborFinset x.val) :
        ∃ y : X, x ≠ y ∧ G.Adj y.val a :=
      (otherHigh G indep one x a ((G.mem_neighborFinset x.val a).mp ha)).exists
    choose f hf using existsPartner
    suffices (G.neighborFinset x.val).card = (M.neighborFinset x).card by
      exact this.symm.trans ((degrees _).resolve_left x.property)
    refine card_bij f (fun a ha => (M.mem_neighborFinset x _).mpr
      ⟨(hf a ha).1, a, (G.mem_neighborFinset _ _).mp ha, (hf a ha).2⟩) ?_ ?_
    · intro a ha b hb e
      have hne : x.val ≠ (f a ha).val := fun h => (hf a ha).1 (Subtype.ext h)
      have hfb := (hf b hb).2
      rw [← e] at hfb
      exact card_le_one_iff.mp (pair _ _ hne)
        (mem_inter.mpr ⟨ha, (G.mem_neighborFinset _ _).mpr (hf a ha).2⟩)
        (mem_inter.mpr ⟨hb, (G.mem_neighborFinset _ _).mpr hfb⟩)
    · intro y hy
      obtain ⟨hne, a, hx, hya⟩ := (M.mem_neighborFinset x _).mp hy
      have ha := (G.mem_neighborFinset _ _).mpr hx
      exact ⟨a, ha, (otherHigh G indep one x a hx).unique (hf a ha) ⟨hne, hya⟩⟩
  · let v : X ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have sep : ∀ x y, ¬ G.Adj (v x) (v y) :=
      fun x y h => (indep h).elim x.property y.property
    intro m hm hc
    apply liftCycle M G v sep (fun _ _ h => h.2) _ hm hc
    intro x y z hne hx hy w hw
    by_cases hwx : w = x
    · exact .inl hwx
    · exact .inr ((otherHigh G indep one x z hx).unique ⟨Ne.symm hwx, hw⟩ ⟨hne, hy⟩)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    51 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    13 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∃ a b c, M.Adj a b ∧ M.Adj b c ∧ M.Adj c a) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn G _ _ h17 _ hr degrees indep one _ pair no8 _ _ _
  let X := {v // G.degree v ≠ 3}
  have hc : 3 * Fintype.card X = n := by
    have h := card_filter_add_card_filter_not (s := univ) (fun z => G.degree z = 3)
    rw [card_univ, Fintype.card_fin] at h
    change 3 * Fintype.card {v // G.degree v ≠ 3} = n
    rw [Fintype.card_subtype]
    change 3 * (univ.filter (fun z => ¬ G.degree z = 3)).card = n
    omega
  have small : Fintype.card X ≤ 100 := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨M, reg, lift⟩ := contract G degrees indep one pair
  have free : ¬ cycleGraph 4 ⊑ M := fun h => no8 (lift 4 (by decide) h)
  have found : ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ M := by
    by_cases eight : cycleGraph 8 ⊑ M
    · exact ⟨3, le_rfl, eight⟩
    have nb : ¬ M.IsBipartite := by
      rintro ⟨c⟩
      exact eight (bipartiteCycle reg c free v small)
    have casesM : cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M := by
      by_cases tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a
      · have lower := reachFour reg tri free eight v univ (mem_univ _)
          (fun _ _ _ _ _ _ _ _ => mem_univ _)
        rw [card_univ] at lower
        exact h1 X M lower small reg free eight nb tri
      · push Not at tri
        obtain ⟨T, ht, path⟩ := branches reg free v (M.neighborFinset v) (by rfl)
        have hv : v ∉ T := fun h => (path v h).1 rfl
        have lower := card_le_univ (insert v T)
        rw [card_insert_of_notMem hv, ht, card_neighborFinset_eq_degree, reg v] at lower
        exact h2 X M lower small reg free eight nb tri
    rcases casesM with c | c | c
    · exact ⟨4, by decide, c⟩
    · exact ⟨5, by decide, c⟩
    · exact ⟨6, by decide, c⟩
  obtain ⟨k, hk, cycle⟩ := found
  have len : 3 ≤ 2 ^ k := le_trans (by decide : 3 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨w, c, cyc, hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < 2 * 2 ^ k)).mp
    (lift _ len cycle)
  exact ⟨k + 1, w, c, by omega, cyc, hlen.trans Nat.pow_succ'.symm⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
