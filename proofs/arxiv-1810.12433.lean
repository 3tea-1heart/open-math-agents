import OMAStatements.S_arxiv_1810_12433
open OMA.S_arxiv_1810_12433
open Filter Finset SimpleGraph
open scoped Topology Classical
noncomputable section

/-
Shifted Chvátal resilience for Hamilton cycles

Suppose that the surviving graph has no spanning cycle. Choose an auxiliary
spanning path P whose addition still gives no spanning cycle. In the surviving
graph choose a sparse expanding K so that adding any other surviving edge
increases a weighted count of cycle completions by at most δ. The graph D of
all edges satisfying this last bound is determined by P and K alone.

The probabilistic argument gives degree estimates for all such D at once.
In deletion order these estimates allow us to enlarge D in a bounded number
of rounds by edges of large previous degree sum. We compare two counts at
the final round. Rotating at both ends of P gives many pairs that could close
a cycle. Conversely a two-edge exchange recursively bounds this count by the
small increases in the weighted count at the initial round.

The deterministic argument ends at deterministic. The random graph estimates
are combined in finite_estimate, which gives failure probability at most 5/n.
-/

namespace Shifted
abbrev V (n : ℕ) := Fin n
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Arc (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

section Paths
variable {x y z u v : V n} {L A B : List (V n)} {G H P : Graph n}

structure Span (L : List (V n)) (x y : V n) : Prop where
  nd : L.Nodup
  len : L.length = n
  fst : L.head? = some x
  lst : L.getLast? = some y

lemma Span.mem (h : Span L x y) (v : V n) : v ∈ L := by
  have hh : L.toFinset = univ := eq_univ_of_card _ <| by
    rw [List.toFinset_card_of_nodup h.nd, h.len, Fintype.card_fin]
  simpa only [List.mem_toFinset] using (show v ∈ L.toFinset by rw [hh]; exact mem_univ _)

lemma Span.rev (h : Span L x y) : Span L.reverse y x :=
  ⟨by simpa using h.nd, by simpa using h.len, by simpa using h.lst, by simpa using h.fst⟩

def Step (L : List (V n)) (x y : V n) : Prop :=
  ∃ A B, L = A ++ x :: y :: B

lemma Step.flip (h : Step L x y) : Step L.reverse y x := by
  obtain ⟨A,B,rfl⟩ := h
  exact ⟨B.reverse,A.reverse,by simp⟩

lemma Step.left (h : Step L x y) : x ∈ L := by
  obtain ⟨A,B,rfl⟩ := h
  simp

lemma Step.right (h : Step L x y) : y ∈ L := by
  obtain ⟨A,B,rfl⟩ := h
  simp

lemma Step.ne (h : Step L x y) (hd : L.Nodup) : x ≠ y := by
  obtain ⟨A,B,rfl⟩ := h
  have := (List.nodup_append.mp hd).2.1
  simp at this
  exact this.1.1

lemma Step.unique (h : Step L x y) (hd : L.Nodup) (h' : Step L x z) : y = z := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨C,D,e⟩ := h'
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using (List.cons.inj (List.cons.inj e).2).1
    | cons c C =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      have h0 := (List.nodup_cons.mp hd).1
      rw [e.2] at h0
      simp at h0
  | cons a A ih =>
    cases C with
    | nil =>
      have h0 := (List.nodup_cons.mp hd).1
      have ea : a = x := (List.cons.inj e).1
      simp [ea] at h0
    | cons c C => exact ih (List.nodup_cons.mp hd).2 C (List.cons.inj e).2

lemma Step.uniqueLeft (h : Step L y x) (hd : L.Nodup) (h' : Step L z x) : y = z :=
  h.flip.unique (by simpa using hd) h'.flip

lemma Step.split (h : Step L u v) :
    ∃ A B, L = A ++ B ∧ A.getLast? = some u ∧ B.head? = some v := by
  obtain ⟨A,B,rfl⟩ := h
  exact ⟨A ++ [u],v :: B,by simp,by simp,rfl⟩


lemma step_of_split (hl : A.getLast? = some u) (hr : B.head? = some v) :
    Step (A ++ B) u v := by
  obtain ⟨C,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  obtain ⟨D,rfl⟩ := List.head?_eq_some_iff.mp hr
  exact ⟨C,D,by simp⟩

lemma step_chain {R : V n → V n → Prop} :
    L.IsChain R ↔ ∀ x y, Step L x y → R x y := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  unfold Step
  exact ⟨by rintro h x y ⟨A,B,e⟩; exact h e,
    by intro h _ _ _ _ e; exact h _ _ ⟨_,_,e⟩⟩

def line (L : List (V n)) : Graph n := SimpleGraph.fromRel (Step L)

lemma line_adj (h : L.Nodup) : (line L).Adj x y ↔ Step L x y ∨ Step L y x := by
  rw [line, SimpleGraph.fromRel_adj]
  exact ⟨fun a => a.2, fun a => ⟨a.elim (fun b => b.ne h) (fun b => (b.ne h).symm),a⟩⟩

lemma line_le (h : L.Nodup) : line L ≤ G ↔ L.IsChain G.Adj := by
  rw [step_chain]
  refine ⟨fun a i j b => a ((line_adj h).mpr (.inl b)),?_⟩
  intro a i j b
  exact ((line_adj h).mp b).elim (a _ _) (fun e => (a _ _ e).symm)

def nbr (G : Graph n) (x : V n) : Finset (V n) := univ.filter (G.Adj x)

@[simp] lemma nbr_mem : y ∈ nbr G x ↔ G.Adj x y := by simp [nbr]

lemma nbr_card (G : Graph n) (x : V n) : (nbr G x).card = (G.neighborSet x).ncard := by
  have he : (nbr G x : Set (V n)) = G.neighborSet x := by ext; simp
  rw [← he,Set.ncard_coe_finset]

lemma line_deg (hd : L.Nodup) (x : V n) : (nbr (line L) x).card ≤ 2 := by
  let S := univ.filter (Step L x)
  let T := univ.filter (fun y => Step L y x)
  have e : nbr (line L) x ⊆ S ∪ T := by
    intro y hy
    simpa [S,T] using (line_adj hd).mp (nbr_mem.mp hy)
  have hs : S.card ≤ 1 := card_le_one.mpr fun _ hu _ hv =>
    ((mem_filter.mp hu).2 : Step L x _).unique hd (mem_filter.mp hv).2
  have ht : T.card ≤ 1 := card_le_one.mpr fun _ hu _ hv =>
    ((mem_filter.mp hu).2 : Step L _ x).uniqueLeft hd (mem_filter.mp hv).2
  exact (card_le_card e).trans ((card_union_le S T).trans (Nat.add_le_add hs ht))

def spread (G : Graph n) (S : Finset (V n)) := S.biUnion (nbr G)

lemma spread_mem {S : Finset (V n)} : y ∈ spread G S ↔ ∃ x ∈ S, G.Adj x y := by
  simp only [spread,mem_biUnion,nbr_mem]

lemma line_spread (hd : L.Nodup) (S : Finset (V n)) :
    (spread (line L) S).card ≤ 2*S.card := by
  refine card_biUnion_le.trans ?_
  simpa [mul_comm] using sum_le_sum (s := S) (fun i _ => line_deg hd i)

def path (G : Graph n) (x y : V n) := ∃ L, Span L x y ∧ L.IsChain G.Adj
def tour (G : Graph n) := ∃ x y, path G x y ∧ G.Adj x y

lemma tour.inc (g : tour G) (h : G ≤ H) : tour H := by
  obtain ⟨x,y,⟨L,f,c⟩,a⟩ := g
  exact ⟨x,y,⟨L,f,(line_le f.nd).mp (((line_le f.nd).mpr c).trans h)⟩,h a⟩

lemma rev_chain (c : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  refine step_chain.mpr fun i j e => (step_chain.mp c j i ?_).symm
  simpa using e.flip

lemma path.rev (g : path G x y) : path G y x := by
  obtain ⟨L,f,c⟩ := g
  exact ⟨_,f.rev,rev_chain c⟩

lemma tour.ham (hn : 3 ≤ n) (g : tour G) : G.IsHamiltonian := by
  obtain ⟨x,y,⟨L,h,c⟩,a⟩ := g
  have hne : L ≠ [] := by intro e; have := h.len; simp [e] at this; omega
  have hf : L.head hne = x := Option.some.inj ((List.head?_eq_some_head hne).symm.trans h.fst)
  have hl : L.getLast hne = y := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h.lst)
  let w := (Walk.ofSupport L hne c).copy hf hl
  have sw : w.support = L := by simp [w, Walk.support_ofSupport]
  have lw := w.length_support
  rw [sw,h.len] at lw
  intro _
  refine ⟨y,Walk.cons a.symm w,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,?_⟩⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_,by rw [Walk.length_cons]; omega⟩
    simpa [Walk.isPath_def, Walk.tail_cons,sw] using h.nd
  · rw [Walk.length_cons,Fintype.card_fin]; omega


lemma Step.cut (e : Step L u v) (h : Span L x y) :
    ∃ A B, L = A ++ B ∧ A.head? = some x ∧ A.getLast? = some u ∧
      B.head? = some v ∧ B.getLast? = some y := by
  obtain ⟨A,B,rfl,ha,hb⟩ := e.split
  have na : A ≠ [] := by intro w; simp [w] at ha
  have nb : B ≠ [] := by intro w; simp [w] at hb
  exact ⟨A,B,rfl,(List.head?_append_of_ne_nil A na).symm.trans h.fst,ha,hb,
    (List.getLast?_append_of_ne_nil A nb).symm.trans h.lst⟩

lemma stitch (a : A.IsChain G.Adj) (b : B.IsChain G.Adj)
    (ha : A.getLast? = some u) (hb : B.head? = some v) (e : G.Adj u v) :
    (A ++ B).IsChain G.Adj := by
  apply List.isChain_append.mpr
  exact ⟨a,b,by simpa [ha,hb] using e⟩

lemma Step.turn (e : Step L u v) (h : Span L x y) (c : L.IsChain G.Adj)
    (a : G.Adj x v) : path G u y := by
  obtain ⟨A,B,rfl,fa,la,fb,lb⟩ := e.cut h
  have na : A.reverse ≠ [] := by intro w; simp at w; simp [w] at la
  have nb : B ≠ [] := by intro w; simp [w] at fb
  have nd : (A.reverse ++ B).Nodup := by
    simpa [List.nodup_append] using h.nd
  obtain ⟨ac,bc,_⟩ := List.isChain_append.mp c
  refine ⟨A.reverse ++ B,⟨nd,by simpa using h.len,?_,?_⟩,
    stitch (rev_chain ac) bc (by simpa using fa) fb a⟩
  · rw [List.head?_append_of_ne_nil _ na,List.head?_reverse,la]
  · rw [List.getLast?_append_of_ne_nil _ nb,lb]

lemma ends_length (hd : L.Nodup) (hf : L.head? = some x) (hl : L.getLast? = some x) :
    L.length = 1 := by
  obtain ⟨B,rfl⟩ := List.head?_eq_some_iff.mp hf
  by_cases e : B = []
  · simp [e]
  have hb : B.getLast? = some x :=
    (List.getLast?_append_of_ne_nil [x] e).symm.trans hl
  obtain ⟨D,rfl⟩ := List.getLast?_eq_some_iff.mp hb
  have := hd.notMem
  simp at this

lemma Span.ne (h : Span L x y) (hn : 3 ≤ n) : x ≠ y := by
  rintro rfl
  have := ends_length h.nd h.fst h.lst
  have := h.len
  omega

lemma crack_aux (hn : 3 ≤ n) (h : Span L x y) (e : Step L u v)
    (c : L.IsChain (G ⊔ edge u v).Adj) (a : (G ⊔ edge u v).Adj x y) :
    path G u v := by
  obtain ⟨A,B,rfl,fa,la,fb,lb⟩ := e.cut h
  obtain ⟨na,nb,dis⟩ := List.nodup_append.mp h.nd
  have ua : u ∈ A := by obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp la; simp
  have vb : v ∈ B := by obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp fb; simp
  have xa : x ∈ A := by obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp fa; simp
  have yb : y ∈ B := by obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp lb; simp
  have noVA : v ∉ A := fun t => dis _ t _ vb rfl
  have noUB : u ∉ B := fun t => dis _ ua _ t rfl
  obtain ⟨aa,bb,_⟩ := List.isChain_append.mp c
  have ga : A.IsChain G.Adj := by
    refine step_chain.mpr fun i j f => ?_
    rcases (sup_adj _ _ _ _).mp (step_chain.mp aa i j f) with ok | bad
    · exact ok
    rcases (edge_adj _ _ _ _).mp bad with ⟨(⟨_,rfl⟩|⟨rfl,_⟩),_⟩
    · exact (noVA f.right).elim
    · exact (noVA f.left).elim
  have gb : B.IsChain G.Adj := by
    refine step_chain.mpr fun i j f => ?_
    rcases (sup_adj _ _ _ _).mp (step_chain.mp bb i j f) with ok | bad
    · exact ok
    rcases (edge_adj _ _ _ _).mp bad with ⟨(⟨rfl,_⟩|⟨_,rfl⟩),_⟩
    · exact (noUB f.left).elim
    · exact (noUB f.right).elim
  have gxy : G.Adj x y := by
    rcases (sup_adj _ _ _ _).mp a with ok | bad
    · exact ok
    rcases (edge_adj _ _ _ _).mp bad with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · have h1 := ends_length na fa la
      have h2 := ends_length nb fb lb
      have h3 := h.len
      rw [List.length_append] at h3
      omega
    · exact (noVA xa).elim
  apply path.rev
  have ane : A ≠ [] := by intro w; simp [w] at la
  have bne : B ≠ [] := by intro w; simp [w] at fb
  exact ⟨B ++ A,⟨List.nodup_append_comm.mpr h.nd,by simpa [Nat.add_comm] using h.len,
    (List.head?_append_of_ne_nil B bne).trans fb,
    (List.getLast?_append_of_ne_nil B ane).trans la⟩,stitch gb ga lb fa gxy.symm⟩

lemma crack (hn : 3 ≤ n) (t : tour (G ⊔ edge u v)) : tour G ∨ path G u v := by
  obtain ⟨x,y,⟨L,h,c⟩,a⟩ := t
  by_cases good : L.IsChain G.Adj
  · rcases (sup_adj _ _ _ _).mp a with ok | bad
    · exact .inl ⟨x,y,⟨L,h,good⟩,ok⟩
    rcases (edge_adj _ _ _ _).mp bad with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact .inr ⟨L,h,good⟩
    · exact .inr (path.rev ⟨L,h,good⟩)
  rw [step_chain] at good
  push Not at good
  obtain ⟨i,j,e,no⟩ := good
  have ij := ((sup_adj _ _ _ _).mp (step_chain.mp c i j e)).resolve_left no
  rcases (edge_adj _ _ _ _).mp ij with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · exact .inr (crack_aux hn h e c a)
  · exact .inr (crack_aux hn h.rev e.flip (rev_chain c) a.symm)


lemma full_tour (hn : 3 ≤ n) : tour (⊤ : Graph n) := by
  let L := (univ : Finset (Fin n)).toList
  have nd : L.Nodup := nodup_toList _
  have h : L.length = n := by simp [L]
  have ne : L ≠ [] := by intro w; simp [w] at h; omega
  have s : Span L (L.head ne) (L.getLast ne) :=
    ⟨nd,h,List.head?_eq_some_head ne,List.getLast?_eq_some_getLast ne⟩
  exact ⟨_,_,⟨L,s,(line_le nd).mp le_top⟩,(top_adj _ _).mpr (s.ne hn)⟩

-- In an edge-maximal graph without a tour, any missing edge closes a
-- spanning path. This lets the later rotations start even for disconnected G.
lemma get_base (hn : 3 ≤ n) (notHam : ¬G.IsHamiltonian) :
    ∃ (L : List (V n)) (x y : V n), Span L x y ∧ ¬ tour (G ⊔ line L) := by
  let T := (univ : Finset (Graph n)).filter fun H => G ≤ H ∧ ¬tour H
  have t : T.Nonempty :=
    ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,fun w => notHam (w.ham hn)⟩⟩
  obtain ⟨H,hh,hmax⟩ := Finset.exists_maximal t
  obtain ⟨gh,no⟩ := (mem_filter.mp hh).2
  have fail : ¬ ((⊤ : Graph n) ≤ H) := fun h => no ((full_tour hn).inc h)
  change ¬ ∀ ⦃u v : V n⦄, (⊤ : Graph n).Adj u v → H.Adj u v at fail
  push Not at fail
  obtain ⟨u,v,uv,nuv⟩ := fail
  have yes : tour (H ⊔ edge u v) := by
    by_contra bad
    have z : H ⊔ edge u v ≤ H := hmax
      (mem_filter.mpr ⟨mem_univ _,gh.trans le_sup_left,bad⟩) le_sup_left
    exact nuv (((edge_le_iff H).mp (le_sup_right.trans z)).resolve_left ((top_adj _ _).mp uv))
  obtain ⟨L,h,c⟩ := (crack hn yes).resolve_left no
  exact ⟨L,u,v,h,fun w => no (w.inc (sup_le gh ((line_le h.nd).mpr c)))⟩

lemma span_code (h : Span L x y) : ∃ f : V n → V n, L = List.ofFn f := by
  have ht := h.len
  unfold V at *
  let f : Fin n → Fin n := fun i => L.get (Fin.cast ht.symm i)
  refine ⟨f,?_⟩
  apply List.ext_getElem
  · simp [ht]
  intro i hi hi'
  simp [f]

lemma Span.pred (h : Span L x y) (hu : u ≠ x) : ∃ v, Step L v u := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem (h.mem u)
  by_cases e : A = []
  · have f := h.fst
    simp [e] at f
    exact (hu f).elim
  exact ⟨A.getLast e,step_of_split (List.getLast?_eq_some_getLast e) rfl⟩

end Paths


section Rotate
variable {G H K P : Graph n} {S T W : Finset (V n)} {x y z : V n} {r : ℕ}
    {L : List (V n)}

-- A path in patch P S can differ from P only by edges with both ends in S.
def patch (P : Graph n) (S : Finset (V n)) : Graph n :=
  P ⊔ SimpleGraph.fromRel (fun x y => x ∈ S ∧ y ∈ S)

lemma patch.base : P ≤ patch P S := le_sup_left

lemma patch.mem (e : (patch P S).Adj x y) : P.Adj x y ∨ (x ∈ S ∧ y ∈ S) := by
  simp only [patch,sup_adj,fromRel_adj] at e
  tauto

lemma patch.add (e : x ≠ y) (a : x ∈ S) (b : y ∈ S) : (patch P S).Adj x y :=
  (sup_adj _ _ _ _).mpr (.inr ((fromRel_adj _ _ _).mpr ⟨e,.inl ⟨a,b⟩⟩))

lemma patch.mono (h : S ⊆ T) : patch P S ≤ patch P T := by
  intro x y e
  rcases patch.mem e with a|⟨a,b⟩
  · exact patch.base a
  · exact patch.add e.ne (h a) (h b)

lemma patch.combine (h : H ≤ patch P W) : patch H S ≤ patch P (W ∪ S) := by
  intro x y e
  rcases patch.mem e with a|⟨a,b⟩
  · exact (patch.mono subset_union_left) (h a)
  · exact patch.add e.ne (mem_union_right _ a) (mem_union_right _ b)

def Expands (G : Graph n) (r : ℕ) :=
  ∀ S : Finset (V n), 0 < S.card → S.card ≤ r → 3*S.card < (spread G S).card

lemma Expands.up (h : Expands G r) (e : G ≤ H) : Expands H r := by
  intro S a b
  refine (h S a b).trans_le (card_le_card ?_)
  intro z hz
  obtain ⟨x,hx,hz⟩ := spread_mem.mp hz
  exact spread_mem.mpr ⟨x,hx,e hz⟩

def hood (P : Graph n) (S : Finset (V n)) := S ∪ spread P S

lemma hood_size (hd : L.Nodup) (S : Finset (V n)) : (hood (line L) S).card ≤ 3*S.card := by
  have h := card_union_le S (spread (line L) S)
  have := line_spread hd S
  unfold hood
  omega

lemma hood_inc (h : S ⊆ T) : hood P S ⊆ hood P T := by
  refine union_subset_union h ?_
  intro y hy
  obtain ⟨x,hx,e⟩ := spread_mem.mp hy
  exact spread_mem.mpr ⟨x,h hx,e⟩

lemma path.inc (g : path G x y) (h : G ≤ H) : path H x y := by
  obtain ⟨L,f,c⟩ := g
  exact ⟨L,f,c.imp (fun ⦃_ _⦄ hj => h hj)⟩

-- Maintain a common set S of first vertices with the last vertex fixed.
-- A pivot outside S and its P-neighbors still has its original path edge
-- to its predecessor. That predecessor is a new possible first vertex.
lemma rotate_many (h : Expands G r) (sl : Span L x y) (eg : line L ≤ G)
    (t : ℕ) (ht : t ≤ r) :
    ∃ S : Finset (V n), S.card = t+1 ∧
      ∀ u ∈ S, path (G ⊓ patch (line L) (hood (line L) S)) u y := by
  induction t with
  | zero =>
    refine ⟨{x},by simp,?_⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    exact ⟨L,sl,(line_le sl.nd).mp (le_inf eg patch.base)⟩
  | succ t ih =>
    obtain ⟨S,s,all⟩ := ih (by omega)
    have hn : ¬spread G S ⊆ hood (line L) S := fun sub =>
      (not_le.mpr (h S (by omega) (by omega))) ((card_le_card sub).trans (hood_size sl.nd S))
    obtain ⟨z,hz,zout⟩ := not_subset.mp hn
    obtain ⟨u,hu,uz⟩ := spread_mem.mp hz
    obtain ⟨M,sm,c⟩ := all u hu
    obtain ⟨w,step⟩ := sm.pred uz.ne.symm
    have f := (inf_adj _ _ _ _).mp (step_chain.mp c w z step)
    have wz : (line L).Adj w z :=
      (patch.mem f.2).resolve_right (fun h => zout h.2)
    have nw : w ∉ S := fun hw => zout (mem_union_right _ (spread_mem.mpr ⟨w,hw,wz⟩))
    let T := insert w S
    have sub : S ⊆ T := subset_insert _ _
    have inc : G ⊓ patch (line L) (hood (line L) S) ≤ G ⊓ patch (line L) (hood (line L) T) :=
      inf_le_inf le_rfl (patch.mono (hood_inc sub))
    refine ⟨T,by rw [show T = insert w S from rfl, card_insert_of_notMem nw,s],?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|old
    · refine step.turn sm (c.imp (fun ⦃_ _⦄ hj => inc hj)) ((inf_adj _ _ _ _).mpr ⟨uz,?_⟩)
      exact patch.add uz.ne (mem_union_left _ (sub hu))
        (mem_union_right _ (spread_mem.mpr ⟨_,mem_insert_self _ _,wz⟩))
    · exact (all v old).inc inc

lemma rotate_patch (h : Expands G r) (g : path (G ⊓ patch P W) x y) :
    ∃ S T : Finset (V n), S.card = r+1 ∧ T.card ≤ W.card+3*(r+1) ∧
      ∀ u ∈ S, path (G ⊓ patch P T) u y := by
  obtain ⟨L,sl,c⟩ := g
  obtain ⟨e1,e2⟩ := le_inf_iff.mp ((line_le sl.nd).mpr c)
  obtain ⟨S,s,all⟩ := rotate_many h sl e1 r le_rfl
  refine ⟨S,W ∪ hood (line L) S,s,?_,fun u hu =>
    (all u hu).inc (inf_le_inf le_rfl (patch.combine e2))⟩
  exact (card_union_le _ _).trans (Nat.add_le_add_left (s ▸ hood_size sl.nd S) _)

end Rotate


-- The edges of a pattern are ordered and oriented. Each gap between
-- successive entries must be an edge of P. This leaves at most 2n ways
-- to prepend an entry to a nonempty pattern. The edges themselves need
-- not all be used by the cycle witnessing wins.
abbrev Pattern (n : ℕ) := List (Arc n)

def demand : Pattern n → Graph n
  | [] => ⊥
  | e :: l => demand l ⊔ edge e.1 e.2

def wins (P K : Graph n) (b : ℕ) (l : Pattern n) : Prop :=
  ∃ W : Finset (V n), W.card ≤ b ∧ tour ((P ⊔ K ⊔ demand l) ⊓ patch P W)

def joiners (P : Graph n) : Pattern n → Finset (V n)
  | [] => univ
  | e :: _ => nbr P e.1

def extendBy (P : Graph n) (l : Pattern n) : Finset (Pattern n) :=
  ((univ : Finset (V n)) ×ˢ joiners P l).image (fun e => e :: l)

def bags (P : Graph n) : ℕ → Finset (Pattern n)
  | 0 => {[]}
  | k+1 => (bags P k).biUnion (extendBy P)

def won (P K : Graph n) (b k : ℕ) : Finset (Pattern n) :=
  (bags P k).filter (wins P K b)

section Count
variable {P K H : Graph n} {b k r : ℕ} {l : Pattern n} {e : Arc n}

@[simp] lemma mem_extendBy : e :: l ∈ extendBy P l ↔ e.2 ∈ joiners P l := by
  simp [extendBy]

@[simp] lemma mem_bags : e :: l ∈ bags P (k+1) ↔ l ∈ bags P k ∧ e.2 ∈ joiners P l := by
  rcases e with ⟨x,y⟩
  simp [bags,extendBy]

lemma bags_cons {l : Pattern n} (h : l ∈ bags P (k+1)) :
    ∃ e t, l = e :: t ∧ t ∈ bags P k ∧ e.2 ∈ joiners P t := by
  obtain ⟨t,ht,h⟩ := mem_biUnion.mp h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact ⟨e,t,rfl,ht,(mem_product.mp he).2⟩

lemma wins.up (h : wins P K b l) (inc : K ≤ H) : wins P H b l := by
  obtain ⟨W,a,t⟩ := h
  exact ⟨W,a,t.inc (inf_le_inf (sup_le_sup (sup_le_sup le_rfl inc) le_rfl) le_rfl)⟩

lemma wins.strip (h : wins P K b (e :: l)) : wins P (K ⊔ edge e.1 e.2) b l := by
  obtain ⟨W,a,t⟩ := h
  exact ⟨W,a,t.inc (by simp only [demand]; exact le_of_eq (by ac_rfl))⟩

lemma won_up (inc : K ≤ H) : won P K b k ⊆ won P H b k := by
  intro l hl
  obtain ⟨a,c⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨a,c.up inc⟩

def Thin (P : Graph n) := ∀ v, (nbr P v).card ≤ 2

lemma extend_bound (h : Thin P) (l : Pattern n) :
    (extendBy P l).card ≤ n * (if l = [] then n else 2) := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  cases l with
  | nil => simp [joiners,V]
  | cons e l => simpa [joiners] using h e.1

lemma bags_size (h : Thin P) (hn : 1 ≤ n) (k : ℕ) :
    (bags P k).card ≤ 2^k * n^(k+1) := by
  induction k with
  | zero => simpa [bags] using hn
  | succ k ih =>
    rw [bags]
    cases k with
    | zero =>
      have a := extend_bound h []
      simpa [bags,pow_two] using a.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    | succ k =>
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _l ∈ bags P (k+1), (n * 2) := by
          refine sum_le_sum fun l hl => ?_
          obtain ⟨e,t,rfl,_⟩ := bags_cons hl
          simpa using extend_bound h (e :: t)
        _ = (bags P (k+1)).card * (n * 2) := by simp
        _ ≤ 2^(k+1) * n^(k+1+1) * (n*2) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

end Count


section Potential
variable {P K H F K₀ : Graph n} {m b k r : ℕ} {δ : ℝ} {x y : V n}

def fee (m : ℕ) : ℝ := ((m:ℝ)+1)^2 * 2^m

def levels (m : ℕ) := range (m+1) ×ˢ range (m+1)

-- Divide a length-k count by n^k, so summing over every allowed length
-- and every support budget still gives a bound linear in n for fixed m.
def score (P K : Graph n) (r m : ℕ) : ℝ :=
  ∑ i ∈ levels m, ((won P K (r+i.1) i.2).card : ℝ) / (n:ℝ)^i.2

def allowed (P K : Graph n) (r m : ℕ) (δ : ℝ) : Graph n :=
  fromRel fun x y => score P (K ⊔ edge x y) r m ≤ score P K r m + δ

lemma allowed_cost (h : (allowed P K r m δ).Adj x y) :
    score P (K ⊔ edge x y) r m ≤ score P K r m + δ := by
  rcases ((fromRel_adj _ _ _).mp h).2 with a|a
  · exact a
  · rwa [edge_comm]

lemma score_bound (hn : 0 < n) (hp : Thin P) (K : Graph n) (r m : ℕ) :
    score P K r m ≤ fee m * n := by
  have z : (0:ℝ) < n := by exact_mod_cast hn
  unfold score
  calc
    _ ≤ ∑ _i ∈ levels m, (2:ℝ)^m * n := by
      apply sum_le_sum
      intro i hi
      have k : i.2 ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hi).2)
      have a : (won P K (r+i.1) i.2).card ≤ 2^m * n^(i.2+1) :=
        (card_le_card (filter_subset _ _)).trans ((bags_size hp hn i.2).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) k)))
      rw [div_le_iff₀ (by positivity)]
      rw [mul_assoc,mul_comm (n:ℝ),← pow_succ]
      exact_mod_cast a
    _ = _ := by
      simp only [sum_const,levels,card_product,card_range,nsmul_eq_mul,fee]
      push_cast
      ring

lemma marginal (hn : 0 < n) (h : (allowed P K r m δ).Adj x y)
    (hb : b ≤ m) (hk : k ≤ m) :
    ((won P (K ⊔ edge x y) (r+b) k \ won P K (r+b) k).card : ℝ) ≤ δ * n^k := by
  let H := K ⊔ edge x y
  let f := fun (J : Graph n) (i : ℕ × ℕ) =>
    ((won P J (r+i.1) i.2).card : ℝ) / (n:ℝ)^i.2
  have mono (i : ℕ × ℕ) : f K i ≤ f H i :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (won_up le_sup_left)))
      (by positivity)
  have hsum := single_le_sum (s := levels m) (f := fun i => f H i - f K i)
    (fun i _ => sub_nonneg.mpr (mono i))
    (show (b,k) ∈ levels m from mem_product.mpr ⟨mem_range.mpr (by simpa using hb),
      mem_range.mpr (by simpa using hk)⟩)
  rw [sum_sub_distrib] at hsum
  have d : f H (b,k) - f K (b,k) ≤ δ :=
    hsum.trans (sub_le_iff_le_add'.mpr (allowed_cost h))
  have z : (0:ℝ) < n := by exact_mod_cast hn
  have sub : won P K (r+b) k ⊆ won P H (r+b) k := won_up le_sup_left
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n^k)).mp (by rw [sub_div]; exact d)

lemma edge_incr (K : Graph n) (x y : V n) :
    ((K ⊔ edge x y).edgeSet.ncard : ℝ) ≤ K.edgeSet.ncard + (1:ℝ) := by
  have h : (K ⊔ edge x y).edgeSet ⊆ insert s(x,y) K.edgeSet := by
    rw [edgeSet_sup,edgeSet_edge]
    intro e he
    rcases he with a|a
    · exact Set.mem_insert_of_mem _ a
    · exact Or.inl a.1
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_insert_le _ _)

-- Maximize the score minus δ times the edge count. Comparing with K₀
-- controls the size of K, and comparing with K plus one edge gives F ≤ D.
set_option maxHeartbeats 600000 in
lemma core (hn : 0 < n) (hp : Thin P) (hδ : 0 < δ) (h0 : K₀ ≤ F) (r m : ℕ) :
    ∃ K : Graph n, K₀ ≤ K ∧ K ≤ F ∧ F ≤ allowed P K r m δ ∧
      ((K.edgeSet.ncard : ℝ) ≤ K₀.edgeSet.ncard + fee m / δ * n) := by
  let f := fun K : Graph n => score P K r m - δ * K.edgeSet.ncard
  let T := univ.filter fun K : Graph n => K₀ ≤ K ∧ K ≤ F
  have t0 : K₀ ∈ T := mem_filter.mpr ⟨mem_univ _,le_rfl,h0⟩
  obtain ⟨K,hk,best⟩ := exists_max_image T f ⟨K₀,t0⟩
  obtain ⟨k0,kf⟩ := (mem_filter.mp hk).2
  refine ⟨K,k0,kf,?_,?_⟩
  · intro x y a
    have t : K ⊔ edge x y ∈ T := mem_filter.mpr ⟨mem_univ _,k0.trans le_sup_left,
      sup_le kf ((edge_le_iff F).mpr (.inr a))⟩
    have cost := best _ t
    have le := mul_le_mul_of_nonneg_left (edge_incr K x y) hδ.le
    refine (fromRel_adj _ _ _).mpr ⟨a.ne,.inl ?_⟩
    unfold f at cost
    linarith only [cost,le]
  · have cost := best _ t0
    have pos : 0 ≤ score P K₀ r m := by
      exact sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    unfold f at cost
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hδ]
    linarith only [cost,pos,score_bound hn hp K r m]

end Potential


section Exchange
variable {P K H R : Graph n} {x y u v : V n} {b : ℕ} {l : Pattern n}
    {W : Finset (V n)} {L : List (V n)}

lemma expose (hn : 3 ≤ n) (h : wins P K b ((x,y) :: l)) (no : ¬wins P K b l) :
    ∃ W : Finset (V n), W.card ≤ b ∧ path ((P ⊔ K ⊔ demand l) ⊓ patch P W) x y := by
  obtain ⟨W,w,g⟩ := h
  have hle : (P ⊔ K ⊔ demand ((x,y) :: l)) ⊓ patch P W ≤
      ((P ⊔ K ⊔ demand l) ⊓ patch P W) ⊔ edge x y := by
    intro i j e
    simp only [demand,inf_adj,sup_adj] at e ⊢
    tauto
  exact ⟨W,w,(crack hn (g.inc hle)).resolve_left (fun t => no ⟨W,w,t⟩)⟩

lemma bridge (h : Span L x y) (c : L.IsChain ((P ⊔ K ⊔ demand l) ⊓ patch P W).Adj)
    (w : W.card ≤ b) (f : Step L u v) (xv : x ≠ v) (uy : u ≠ y) :
    wins P K (b+4) ((x,v) :: (u,y) :: l) := by
  let S := insert x (insert v (insert u (insert y W)))
  have incl : W ⊆ S := by
    intro z hz
    simp [S,hz]
  let J := (P ⊔ K ⊔ demand ((x,v) :: (u,y) :: l)) ⊓ patch P S
  have up : (P ⊔ K ⊔ demand l) ⊓ patch P W ≤ J := by
    refine inf_le_inf (sup_le_sup le_rfl ?_) (patch.mono incl)
    exact le_sup_left.trans le_sup_left
  have a : J.Adj x v := by
    refine (inf_adj _ _ _ _).mpr ⟨?_, patch.add xv (by simp [S]) (by simp [S])⟩
    simp [demand,sup_adj,edge_adj,xv]
  have d : J.Adj u y := by
    refine (inf_adj _ _ _ _).mpr ⟨?_, patch.add uy (by simp [S]) (by simp [S])⟩
    simp [demand,sup_adj,edge_adj,uy]
  refine ⟨S,?_,u,y,f.turn h (c.imp (fun ⦃_ _⦄ hj => up hj)) a,d⟩
  unfold S
  have e1 := card_insert_le y W
  have e2 := card_insert_le u (insert y W)
  have e3 := card_insert_le v (insert u (insert y W))
  have e4 := card_insert_le x (insert v (insert u (insert y W)))
  omega

def switches (P K R : Graph n) (b : ℕ) (x y : V n) (l : Pattern n) : Finset (Arc n) :=
  univ.filter fun a => P.Adj a.1 a.2 ∧ R.Adj x a.1 ∧ R.Adj a.2 y ∧
    wins P K (b+4) ((x,a.1) :: (a.2,y) :: l)

-- Deleting a necessary first edge xy exposes an x-to-y path. For v outside
-- the support, its predecessor u lies next to it on P. Intersect predecessors
-- of neighbors of x with neighbors of y to count choices of xv and uy.
lemma many_switches (hn : 3 ≤ n) (h : wins P K b ((x,y) :: l))
    (no : ¬wins P K b l) (R : Graph n) :
    (nbr R x).card + (nbr R y).card ≤ n + b + (switches P K R b x y l).card := by
  obtain ⟨W,w,L,s,c⟩ := expose hn h no
  let A := nbr R x \ W
  let B := nbr R y
  have pre : ∀ v ∈ A, ∃ u, Step L u v :=
    fun v hv => s.pred (nbr_mem.mp (mem_sdiff.mp hv).1).ne.symm
  let _ : Nonempty (V n) := ⟨x⟩
  choose! f hf using pre
  have inj : Set.InjOn f (A : Set (V n)) := by
    intro u hu v hv e
    have z := hf u hu
    rw [e] at z
    exact z.unique s.nd (hf v hv)
  let I := A.image f ∩ B
  have sub : I ⊆ (switches P K R b x y l).image Prod.snd := by
    intro u hu
    obtain ⟨a,d⟩ := mem_inter.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp a
    have step := hf v hv
    have ex := nbr_mem.mp (mem_sdiff.mp hv).1
    have ey := (nbr_mem.mp d).symm
    have ep : P.Adj (f v) v :=
      (patch.mem ((inf_adj _ _ _ _).mp (step_chain.mp c _ _ step)).2).resolve_right
        (fun a => (mem_sdiff.mp hv).2 a.2)
    exact mem_image.mpr ⟨(v,f v),mem_filter.mpr ⟨mem_univ _,ep.symm,ex,ey,
      bridge s c w step ex.ne ey.ne⟩,rfl⟩
  have a := (card_le_card sub).trans card_image_le
  have d := card_union_add_card_inter (A.image f) B
  rw [card_image_of_injOn inj] at d
  have e : (A.image f ∪ B).card ≤ n := by
    simpa [V] using card_le_univ (A.image f ∪ B)
  have z : (nbr R x).card ≤ A.card + W.card := by
    exact (card_le_card (show nbr R x ⊆ A ∪ W from fun i hi =>
      if t : i ∈ W then mem_union_right _ t else mem_union_left _ (mem_sdiff.mpr ⟨hi,t⟩))).trans
      (card_union_le A W)
  change (nbr R x).card + B.card ≤ _
  unfold I at a
  omega

end Exchange


section PatternBound
variable {P K : Graph n} {r m b k i : ℕ} {δ a : ℝ}
  {O : ℕ → Graph n} {l : Pattern n} {ts : List ℕ}

def fits (O : ℕ → Graph n) : List ℕ → Pattern n → Prop
  | [], [] => True
  | i :: ts, e :: l => (O i).Adj e.1 e.2 ∧ fits O ts l
  | _, _ => False

def targets (P K : Graph n) (O : ℕ → Graph n) (b : ℕ) (ts : List ℕ) :=
  (won P K b ts.length).filter (fits O ts)

lemma target_iff : l ∈ targets P K O b ts ↔
    l ∈ bags P ts.length ∧ wins P K b l ∧ fits O ts l := by
  simp [targets,won,and_assoc]

lemma target_nil (no : ¬tour (P ⊔ K)) (O : ℕ → Graph n) (b : ℕ) :
    targets P K O b [] = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨h,⟨W,w,g⟩,_⟩ := target_iff.mp hl
  simp [bags] at h
  subst l
  exact no (g.inc (by simp [demand]))

def reusable (P K : Graph n) (O : ℕ → Graph n) (b : ℕ) (ts : List ℕ) :=
  (targets P K O b ts).biUnion (extendBy P)

lemma reuse_bound (thin : Thin P) (no : ¬tour (P ⊔ K)) (O : ℕ → Graph n) (ts : List ℕ)
    (b : ℕ) : (reusable P K O b ts).card ≤ (targets P K O b ts).card * (n*2) := by
  cases ts with
  | nil => simp [reusable,target_nil no]
  | cons i ts =>
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _l ∈ targets P K O b (i :: ts), n * 2 := by
        refine sum_le_sum fun l hl => ?_
        have g := (target_iff.mp hl).1
        rw [List.length_cons] at g
        obtain ⟨e,t,rfl,_⟩ := bags_cons g
        simpa using extend_bound thin (e :: t)
      _ = _ := by simp

def charges (P K : Graph n) (O : ℕ → Graph n) (b k : ℕ) (e : Arc n) :=
  if (O 0).Adj e.1 e.2 then
    (won P (K ⊔ edge e.1 e.2) b k \ won P K b k).image (fun l => e :: l)
  else ∅

def fresh (P K : Graph n) (O : ℕ → Graph n) (b k : ℕ) :=
  (univ : Finset (Arc n)).biUnion (charges P K O b k)

lemma fresh_bound (hn : 0 < n) (ho : O 0 ≤ allowed P K r m δ) (hd : 0 < δ)
    (hb : b ≤ m) (hk : k ≤ m) :
    ((fresh P K O (r+b) k).card : ℝ) ≤ δ * (n:ℝ)^(k+2) := by
  refine (Nat.cast_le.mpr (card_biUnion_le (s := (univ : Finset (Arc n)))
    (t := charges P K O (r+b) k))).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _e : Arc n, δ * (n:ℝ)^k := by
      refine sum_le_sum fun e _ => ?_
      unfold charges
      split
      · rename_i he
        exact (Nat.cast_le.mpr card_image_le).trans (marginal hn (ho he) hb hk)
      · simp only [card_empty,Nat.cast_zero]; positivity
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      simp only [Arc,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      ring

def difficult (P K : Graph n) (O : ℕ → Graph n) (b i : ℕ) (ts : List ℕ) :=
  targets P K O b (i :: ts) \ (reusable P K O b ts ∪ fresh P K O b ts.length)

lemma difficult_spec {x y : V n} (h : (x,y) :: l ∈ difficult P K O b i ts) :
    l ∈ bags P ts.length ∧ y ∈ joiners P l ∧ wins P K b ((x,y) :: l) ∧
      (O i).Adj x y ∧ fits O ts l ∧ ¬wins P K b l ∧ ¬(O 0).Adj x y := by
  obtain ⟨h,bad⟩ := mem_sdiff.mp h
  obtain ⟨g,w,f⟩ := target_iff.mp h
  rw [List.length_cons,mem_bags] at g
  rw [fits] at f
  have no : ¬ wins P K b l := by
    intro t
    apply bad
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨l,target_iff.mpr ⟨g.1,t,f.2⟩,mem_extendBy.mpr g.2⟩)
  refine ⟨g.1,g.2,w,f.1,f.2,no,?_⟩
  intro a
  apply bad
  apply mem_union_right
  refine mem_biUnion.mpr ⟨(x,y),mem_univ _,?_⟩
  simp only [charges,if_pos a]
  exact mem_image.mpr ⟨l,mem_sdiff.mpr ⟨mem_filter.mpr ⟨g.1,w.strip⟩,
    fun v => no (mem_filter.mp v).2⟩,rfl⟩

lemma difficult_cons (h : l ∈ difficult P K O b i ts) : ∃ x y t, l = (x,y) :: t := by
  obtain ⟨g,_⟩ := target_iff.mp (mem_sdiff.mp h).1
  rw [List.length_cons] at g
  obtain ⟨⟨x,y⟩,t,h,_⟩ := bags_cons g
  exact ⟨x,y,t,h⟩

lemma difficult_zero (P K : Graph n) (O : ℕ → Graph n) (b : ℕ) (ts : List ℕ) :
    difficult P K O b 0 ts = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  obtain ⟨x,y,t,rfl⟩ := difficult_cons hl
  obtain ⟨_,_,_,a,_,_,d⟩ := difficult_spec hl
  exact d a

def choices (P K R : Graph n) (b : ℕ) : Pattern n → Finset (Arc n)
  | [] => ∅
  | e :: l => switches P K R b e.1 e.2 l

def replaceHead : (Σ _ : Pattern n, Arc n) → Pattern n
  | ⟨[],_⟩ => []
  | ⟨e :: l,a⟩ => (e.1,a.1) :: (a.2,e.2) :: l

-- Replacing xy by xv,uy retains the link to the tail. Reading back the
-- first two entries recovers both xy and the chosen cut, giving an injection.
lemma charge_split (hn : 3 ≤ n)
    (step : ∀ x y, (O (i+1)).Adj x y → ¬(O 0).Adj x y →
      (n:ℝ) + b + a*n ≤ ((nbr (O i) x).card:ℝ) + (nbr (O i) y).card)
    (ts : List ℕ) :
    ((difficult P K O b (i+1) ts).card:ℝ) * (a*n) ≤
      ((targets P K O (b+4) (i :: i :: ts)).card:ℝ) := by
  let S := difficult P K O b (i+1) ts
  let f := choices P K (O i) b
  have low (l) (hl : l ∈ S) : a*n ≤ ((f l).card:ℝ) := by
    obtain ⟨x,y,t,rfl⟩ := difficult_cons hl
    obtain ⟨_,_,w,xy,_,no,h⟩ := difficult_spec hl
    have v := many_switches hn w no (O i)
    change a*n ≤ ((switches P K (O i) b x y t).card:ℝ)
    have vr : ((nbr (O i) x).card:ℝ) + (nbr (O i) y).card ≤
        (n:ℝ) + b + (switches P K (O i) b x y t).card := by exact_mod_cast v
    linarith only [vr,step x y xy h]
  have bound : (S.sigma f).card ≤ (targets P K O (b+4) (i :: i :: ts)).card := by
    apply card_le_card_of_injOn replaceHead
    · rintro ⟨l,⟨v,u⟩⟩ hl
      obtain ⟨hl,hvu⟩ := mem_sigma.mp hl
      obtain ⟨x,y,t,rfl⟩ := difficult_cons hl
      obtain ⟨g,j,_,_,ft,_⟩ := difficult_spec hl
      change (v,u) ∈ switches P K (O i) b x y t at hvu
      obtain ⟨a,d,e,w⟩ := (mem_filter.mp hvu).2
      refine target_iff.mpr ⟨?_,w,?_⟩
      · simp only [replaceHead,List.length_cons,mem_bags,joiners,nbr_mem]
        exact ⟨⟨g,j⟩,a.symm⟩
      · exact ⟨d,e,ft⟩
    · rintro ⟨l,⟨v,u⟩⟩ hl ⟨l',⟨v',u'⟩⟩ hl' h
      obtain ⟨x,y,t,rfl⟩ := difficult_cons (mem_sigma.mp hl).1
      obtain ⟨x',y',t',rfl⟩ := difficult_cons (mem_sigma.mp hl').1
      simp only [replaceHead,List.cons.injEq,Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      rfl
  refine le_trans ?_ (Nat.cast_le.mpr bound)
  rw [card_sigma,Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum low

end PatternBound


section Induct
variable {P K : Graph n} {r m b k : ℕ} {δ a : ℝ} {O : ℕ → Graph n}

-- Replacing a level i+1 edge by two level i edges strictly decreases cost,
-- even though it increases length. Each replacement needs four more vertices
-- in the support of the tour.
def cost : List ℕ → ℕ
  | [] => 0
  | i :: ts => 3^i + cost ts

lemma length_cost (ts : List ℕ) : ts.length ≤ cost ts := by
  induction ts with
  | nil => simp [cost]
  | cons i ts ih =>
    rw [List.length_cons,cost]
    have : 0 < 3^i := by positivity
    omega

def Tree (O : ℕ → Graph n) (a : ℝ) (B : ℕ) : Prop :=
  ∀ i x y, (O (i+1)).Adj x y → ¬(O 0).Adj x y →
    (n:ℝ) + B + a*n ≤ ((nbr (O i) x).card:ℝ) + (nbr (O i) y).card

def amp (a : ℝ) (k : ℕ) : ℝ := (3 + 1/a)^k

lemma amp_ge (ha : 0 < a) (k : ℕ) : 1 ≤ amp a k :=
  one_le_pow₀ (by linarith [show 0 < 1/a by positivity] : (1:ℝ) ≤ 3 + 1/a)

lemma count_cover (P K : Graph n) (O : ℕ → Graph n) (b i : ℕ) (ts : List ℕ) :
    ((targets P K O b (i :: ts)).card : ℝ) ≤
    ((reusable P K O b ts).card:ℝ) + (fresh P K O b ts.length).card +
      (difficult P K O b i ts).card := by
  have sub : targets P K O b (i :: ts) ⊆
      (reusable P K O b ts ∪ fresh P K O b ts.length) ∪ difficult P K O b i ts := by
    intro l h
    exact mem_union.mpr (or_iff_not_imp_left.mpr (fun a => mem_sdiff.mpr ⟨h,a⟩))
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma divided (ha : 0 < a) (hn : 0 < n) {x y : ℝ}
    (h : x * (a*n) ≤ y * (n:ℝ)^(k+1)) :
    x ≤ y * (n:ℝ)^k / a := by
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by exact_mod_cast hn)
  rw [mul_assoc, mul_assoc y,← pow_succ]
  exact h

-- Split by the first edge. The tail either already wins, begins to win
-- when the core gains one allowed edge, or is part of a pattern counted
-- via charge_split. Their respective factors in the recurrence are 2, 1
-- and 1/a after normalization by powers of n.
set_option maxHeartbeats 1200000 in
lemma count_bound (hn : 3 ≤ n) (thin : Thin P) (no : ¬tour (P ⊔ K))
    (ha : 0 < a) (hd : 0 < δ) (ho : O 0 ≤ allowed P K r m δ)
    (tr : Tree O a (r+m)) (k b : ℕ) (ts : List ℕ) (budget : b + 4*k ≤ m)
    (capacity : cost ts ≤ k) :
    ((targets P K O (r+b) ts).card : ℝ) ≤ amp a k * δ * (n:ℝ)^(ts.length+1) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  induction k generalizing b ts with
  | zero =>
    have t : ts = [] := List.length_eq_zero_iff.mp (by have := length_cost ts; omega)
    rw [t,target_nil no,card_empty,Nat.cast_zero]
    unfold amp
    positivity
  | succ k ih =>
    have ap : 0 < amp a k := one_pos.trans_le (amp_ge ha k)
    cases ts with
    | nil =>
      rw [target_nil no,card_empty,Nat.cast_zero]
      unfold amp
      positivity
    | cons i ts =>
      rw [cost] at capacity
      have e : 0 < 3^i := by positivity
      have tc : cost ts ≤ k := by omega
      have tl : ts.length ≤ m := by have := length_cost ts; omega
      let Y := amp a k * δ * (n:ℝ)^(ts.length+2)
      have reuse : ((reusable P K O (r+b) ts).card:ℝ) ≤ 2 * Y := by
        have z := reuse_bound thin no O ts (r+b)
        refine (Nat.cast_le.mpr z).trans ?_
        rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
        refine (mul_le_mul_of_nonneg_right (ih b ts (by omega) tc) (by positivity)).trans_eq ?_
        unfold Y
        ring
      have new : ((fresh P K O (r+b) ts.length).card:ℝ) ≤ Y := by
        refine (fresh_bound (by omega) ho hd (by omega) tl).trans ?_
        unfold Y
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd.le (amp_ge ha k)) (by positivity)
      have other : ((difficult P K O (r+b) i ts).card:ℝ) ≤ Y / a := by
        cases i with
        | zero =>
          rw [difficult_zero,card_empty,Nat.cast_zero]
          unfold Y
          positivity
        | succ i =>
          have step : ∀ x y, (O (i+1)).Adj x y → ¬(O 0).Adj x y →
              (n:ℝ) + (↑(r+b):ℝ) + a*n ≤ ((nbr (O i) x).card:ℝ) + (nbr (O i) y).card := by
            intro x y g bad
            have t : (↑(r+b):ℝ) ≤ ↑(r+m) := by exact_mod_cast (by omega : r+b ≤ r+m)
            linarith only [t, tr i x y g bad]
          have h := charge_split (P := P) (K := K) hn step ts
          rw [pow_succ] at capacity
          have h' := ih (b+4) (i :: i :: ts) (by omega) (by simp only [cost]; omega)
          rw [← Nat.add_assoc r b 4, List.length_cons,List.length_cons] at h'
          exact divided ha (by omega) (h.trans h')
      refine (count_cover P K O (r+b) i ts).trans ((add_le_add (add_le_add reuse new) other).trans_eq ?_)
      rw [List.length_cons]
      unfold Y amp
      rw [pow_succ (3 + 1/a)]
      ring

end Induct


section Seed
variable {P K : Graph n} {r b i : ℕ} {X W : Finset (V n)}
    {O : ℕ → Graph n} {x y : V n} {L : List (V n)}

def start (r : ℕ) := 6*(r+1)+2

lemma seed_one (hn : 3 ≤ n) (g : path ((P ⊔ K) ⊓ patch P W) x y)
    (bw : W.card+2 ≤ b) (e : (O i).Adj x y) : [(x,y)] ∈ targets P K O b [i] := by
  obtain ⟨L,h,c⟩ := g
  let T := insert x (insert y W)
  have sub : W ⊆ T := by intro z hz; simp [T,hz]
  have inc : (P ⊔ K) ⊓ patch P W ≤ (P ⊔ K ⊔ demand [(x,y)]) ⊓ patch P T :=
    inf_le_inf le_sup_left (patch.mono sub)
  refine target_iff.mpr ⟨by simp [bags,extendBy,joiners],?_,e,trivial⟩
  refine ⟨T,?_,x,y,⟨L,h,c.imp (fun ⦃_ _⦄ hj => inc hj)⟩,?_⟩
  · have u := card_insert_le y W
    have v := card_insert_le x (insert y W)
    unfold T
    omega
  · refine (inf_adj _ _ _ _).mpr ⟨?_, patch.add (h.ne hn) (by simp [T]) (by simp [T])⟩
    exact (sup_adj _ _ _ _).mpr (.inr ((sup_adj _ _ _ _).mpr
      (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,e.ne⟩))))

-- Rotate once at each end. Discard X in each coordinate of the resulting
-- ordered pairs. Each remaining pair yields a winning singleton pattern.
lemma seed_bound (hn : 3 ≤ n) (ex : Expands K r) (sl : Span L x y)
    (all : ∀ u ∉ X, ∀ v ∉ X, u ≠ v → (O i).Adj u v) :
    (r+1-X.card)^2 ≤ (targets (line L) K O (start r) [i]).card := by
  let G := line L ⊔ K
  have eg : Expands G r := ex.up le_sup_right
  have p : path (G ⊓ patch (line L) ∅) x y :=
    ⟨L,sl,(line_le sl.nd).mp (le_inf le_sup_left patch.base)⟩
  obtain ⟨S,W,s,w,found⟩ := rotate_patch eg p
  have rows (u : V n) (hu : u ∈ S \ X) :
      ∃ T : Finset (V n), r+1-X.card ≤ T.card ∧
        ∀ v ∈ T, [(v,u)] ∈ targets (line L) K O (start r) [i] := by
    obtain ⟨a,d⟩ := mem_sdiff.mp hu
    obtain ⟨T,U,t,z,f⟩ := rotate_patch eg (found u a).rev
    refine ⟨T \ X,?_,?_⟩
    · rw [← t]; exact le_card_sdiff _ _
    intro v hv
    obtain ⟨a',d'⟩ := mem_sdiff.mp hv
    have g := f v a'
    have vu : v ≠ u := by obtain ⟨_,h,_⟩ := g; exact h.ne hn
    apply seed_one hn g _ (all v d' u d vu)
    rw [card_empty] at w
    unfold start
    omega
  choose! T low fit using rows
  have h : ((S \ X).sigma T).card ≤ (targets (line L) K O (start r) [i]).card := by
    apply card_le_card_of_injOn (fun z : Σ _ : V n, V n => [(z.2,z.1)])
    · intro z hz
      exact fit z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2
    · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ he
      simp only [List.cons.injEq,Prod.mk.injEq,and_true] at he
      rcases he with ⟨rfl,rfl⟩
      rfl
  refine le_trans ?_ h
  rw [card_sigma,pow_two]
  have small : r+1-X.card ≤ (S \ X).card := by rw [← s]; exact le_card_sdiff _ _
  refine (Nat.mul_le_mul_right _ small).trans ?_
  simpa using sum_le_sum low

end Seed


section Ranks
variable {D H : Graph n} {σ : Equiv.Perm (V n)} {X : Finset (V n)} {p ε a : ℝ}

def deg (H : Graph n) (x : V n) : ℝ := (H.neighborSet x).ncard

def rank (σ : Equiv.Perm (V n)) (x : V n) : ℝ := ((σ.symm x).val+1 : ℕ)

def Ordered (H : Graph n) (p ε : ℝ) (σ : Equiv.Perm (V n)) : Prop :=
  (∀ i j, i ≤ j → deg H (σ j) ≤ deg H (σ i)) ∧
  ∀ i : Fin n, 2 * (i.val+1) < n →
    let t : ℝ := (i.val+1 : ℕ)
    deg H (σ i) ≤ ((n:ℝ) - t)*p - ε*n*p ∨
      ∃ j : Fin n, (j.val+1 : ℤ) = ⌊(n:ℝ) - t - ε*n⌋ ∧ deg H (σ j) ≤ t*p - ε*n*p

def Profile (D : Graph n) (σ : Equiv.Perm (V n)) (X : Finset (V n)) (a : ℝ) : Prop :=
  ∀ t : ℕ, 0 < t → 2*t < n →
    (∀ x ∉ X, (t:ℝ) ≤ rank σ x → (t:ℝ) + 100*a*n ≤ ((nbr D x).card:ℝ)) ∨
    (∀ y ∉ X, (n:ℝ)-t-100*a*n ≤ rank σ y → (n:ℝ)-t+100*a*n ≤ ((nbr D y).card:ℝ))

lemma rank_pos (σ : Equiv.Perm (V n)) (x : V n) : 0 < rank σ x := by
  unfold rank
  positivity

lemma rank_bound (σ : Equiv.Perm (V n)) (x : V n) : rank σ x ≤ n := by
  unfold rank
  exact_mod_cast (σ.symm x).isLt

lemma rank_small (σ : Equiv.Perm (V n)) (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter fun x => rank σ x < t).card:ℝ) ≤ t := by
  let f := fun x => (σ.symm x).val
  have h : (univ.filter fun x => rank σ x < t).card ≤ (range ⌊t⌋₊).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor (le_of_lt (mem_filter.mp hx).2)))
    · intro u _ v _ e
      exact σ.symm.injective (Fin.ext e)
  rw [card_range] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le ht)

lemma Ordered.at_rank (o : Ordered H p ε σ) {i : Fin n} {x : Fin n}
    (h : ((i.val+1:ℕ):ℝ) ≤ rank σ x) : deg H x ≤ deg H (σ i) := by
  have e : i.val+1 ≤ (σ.symm x).val+1 := Nat.cast_le.mp h
  have f : i ≤ σ.symm x := Nat.le_of_succ_le_succ e
  simpa using o.1 i _ f

lemma cap (hn : 3 ≤ n) (hp : 0 < p) (big : 1 < ε*n) (o : Ordered H p ε σ)
    (x : V n) : deg H x ≤ (n:ℝ)*p - ε*n*p := by
  let i : Fin n := ⟨0,by omega⟩
  have t := o.at_rank (i := i) (x := x) (Nat.cast_le.mpr (by dsimp [i]; omega))
  rcases o.2 i (by simp [i]; omega) with h|⟨j,_,h⟩
  · simp only [i,zero_add,Nat.cast_one] at h
    linarith
  · simp only [i,zero_add,Nat.cast_one] at h
    have z : 0 ≤ deg H (σ j) := by unfold deg; positivity
    linarith [mul_lt_mul_of_pos_right big hp]

def Accurate (D H : Graph n) (p a : ℝ) (X : Finset (V n)) :=
  ∀ x ∉ X, ((n:ℝ) - (nbr D x).card - 10*a*n)*p ≤ deg H x

lemma profile (hp : 0 < p) (size : 1000*a ≤ ε) (o : Ordered H p ε σ)
    (acc : Accurate D H p a X) (ha : 0 < a) : Profile D σ X a := by
  intro t ht ht'
  let i : Fin n := ⟨t-1,by omega⟩
  have r : i.val+1 = t := by dsimp [i]; omega
  have margin : 1000*a*n ≤ ε*n := mul_le_mul_of_nonneg_right size (by positivity)
  have pos : 0 ≤ a*n := by positivity
  have d := o.2 i (by omega)
  dsimp only at d
  rw [r] at d
  rcases d with f|⟨j,e,f⟩
  · left
    intro x hx ix
    have l := (acc x hx).trans ((o.at_rank (i := i) (by rwa [r])).trans f)
    rw [← sub_mul] at l
    have := le_of_mul_le_mul_right l hp
    linarith
  · right
    intro y hy jy
    have ub : ((j.val+1:ℕ):ℝ) ≤ (n:ℝ)-t-ε*n := by
      have w := Int.floor_le ((n:ℝ)-t-ε*n)
      rw [← e] at w
      push_cast at w ⊢
      exact w
    have l := (acc y hy).trans ((o.at_rank (i := j) (by linarith)).trans f)
    rw [← sub_mul] at l
    have := le_of_mul_le_mul_right l hp
    linarith

-- Use ranks from the original deletion order throughout. Lowering the
-- rank-sum threshold by a*n each round adds all pairs outside X eventually.
def stage (D : Graph n) (σ : Equiv.Perm (V n)) (X : Finset (V n)) (a : ℝ)
    (i : ℕ) : Graph n :=
  D ⊔ fromRel fun x y => x ∉ X ∧ y ∉ X ∧
    2*(n:ℝ) - i*(a*n) ≤ rank σ x + rank σ y

lemma stage_adj (x y : V n) (i : ℕ) : (stage D σ X a i).Adj x y ↔
    D.Adj x y ∨ (x ≠ y ∧ x ∉ X ∧ y ∉ X ∧
      2*(n:ℝ) - i*(a*n) ≤ rank σ x + rank σ y) := by
  rw [stage,sup_adj,fromRel_adj,add_comm (rank σ y)]
  tauto

lemma stage_zero (D : Graph n) (σ : Equiv.Perm (V n)) (X : Finset (V n)) (a : ℝ) :
    stage D σ X a 0 ≤ D := by
  intro x y h
  rcases (stage_adj _ _ _).mp h with e|⟨ne,_,_,le⟩
  · exact e
  · have r : rank σ x = n := by
      simp only [Nat.cast_zero,zero_mul] at le
      linarith [rank_bound σ x,rank_bound σ y]
    have s : rank σ y = n := by
      simp only [Nat.cast_zero,zero_mul] at le
      linarith [rank_bound σ x,rank_bound σ y]
    have e : (σ.symm x).val+1 = (σ.symm y).val+1 := Nat.cast_injective (R := ℝ) (r.trans s.symm)
    exact (ne (σ.symm.injective (Fin.ext (Nat.succ.inj e)))).elim

lemma stage_last (D : Graph n) (σ : Equiv.Perm (V n)) (X : Finset (V n)) {j : ℕ}
    (h : 2 ≤ (j:ℝ)*a) : ∀ x ∉ X, ∀ y ∉ X, x ≠ y → (stage D σ X a j).Adj x y := by
  intro x hx y hy ne
  refine (stage_adj _ _ _).mpr (.inr ⟨ne,hx,hy,?_⟩)
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)),rank_pos σ x,rank_pos σ y]

lemma prev_degree (_ha : 0 < a) (big : 1 ≤ a*n) (xs : (X.card:ℝ) ≤ a*n)
    (i : ℕ) (x y : V n) (hx : x ∉ X)
    (f : 2*(n:ℝ) - (↑(i+1:ℕ):ℝ)*(a*n) ≤ rank σ x + rank σ y) :
    (n:ℝ) - rank σ y - 3*a*n ≤ ((nbr (stage D σ X a i) x).card:ℝ) := by
  let t := rank σ y + a*n
  let S := univ.filter fun v => rank σ v < t
  let T := nbr (stage D σ X a i) x
  have sub : univ ⊆ S ∪ X ∪ insert x T := by
    intro v _
    by_cases hh : rank σ v < t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    by_cases h : v ∈ X
    · exact mem_union_left _ (mem_union_right _ h)
    refine mem_union_right _ (mem_insert.mpr ?_)
    rcases eq_or_ne v x with rfl|ne
    · exact Or.inl rfl
    right
    refine nbr_mem.mpr ((stage_adj _ _ _).mpr (.inr ⟨ne.symm,hx,h,?_⟩))
    unfold t at hh
    push_cast at f
    linarith
  have z := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_insert_le _ _)))
  rw [card_univ,Fintype.card_fin] at z
  have z' : (n:ℝ) ≤ (S.card:ℝ) + X.card + (T.card+1 : ℝ) := by exact_mod_cast z
  have hS : (S.card:ℝ) ≤ rank σ y + a*n :=
    rank_small σ t ((rank_pos σ y).le.trans (le_add_of_nonneg_right (by positivity)))
  change _ ≤ (T.card:ℝ)
  linarith only [z',hS,big,xs]


-- If the degree sum were too small, the integer just below u minus
-- 30*a*n would lie in the tested range and contradict both alternatives.
lemma force_sum_aux (_hn : 3 ≤ n) (big : 1 ≤ a*n)
    (pro : Profile D σ X a) (x y : V n) (hx : x ∉ X) (hy : y ∉ X)
    (u v : ℝ) (dx : ((nbr D x).card:ℝ) ≤ u) (dy : ((nbr D y).card:ℝ) ≤ v)
    (ex : (n:ℝ)-rank σ y-3*a*n ≤ u) (ey : (n:ℝ)-rank σ x-3*a*n ≤ v)
    (uv : u ≤ v) (mn : 100*a*n ≤ u) :
    (n:ℝ) + 20*a*n ≤ u + v := by
  by_contra! e
  let t := ⌊u-30*a*n⌋₊
  have lo : u-30*a*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : (t:ℝ) ≤ u-30*a*n := Nat.floor_le (by linarith)
  have t0 : 0 < t := by exact_mod_cast (by linarith : (0:ℝ) < t)
  have t' : 2*t < n := by exact_mod_cast (by linarith : (2:ℝ)*t < n)
  rcases pro t t0 t' with h|h
  · linarith [h x hx (by linarith)]
  · linarith [h y hy (by linarith)]

lemma tower (hn : 3 ≤ n) (ha : 0 < a) (big : 1 ≤ a*n) (xs : (X.card:ℝ) ≤ a*n)
    (pro : Profile D σ X a) (mn : ∀ x ∉ X, 100*a*n ≤ ((nbr D x).card:ℝ))
    (B : ℕ) (hB : (B:ℝ) ≤ 15*a*n) :
    Tree (stage D σ X a) a B := by
  intro i x y g no
  have nd : ¬ D.Adj x y := fun e => no ((stage_adj _ _ _).mpr (.inl e))
  obtain ⟨_,hx,hy,f⟩ := ((stage_adj _ _ _).mp g).resolve_left nd
  have d (z : V n) : ((nbr D z).card:ℝ) ≤ (nbr (stage D σ X a i) z).card := by
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro w hw
    exact nbr_mem.mpr ((stage_adj _ _ _).mpr (.inl (nbr_mem.mp hw)))
  have ex := prev_degree (D := D) ha big xs i x y hx f
  have ey := prev_degree (D := D) ha big xs i y x hy (by rwa [add_comm (rank σ y)])
  have e : (n:ℝ) + 20*a*n ≤ ((nbr (stage D σ X a i) x).card:ℝ) +
      (nbr (stage D σ X a i) y).card := by
    rcases le_total ((nbr (stage D σ X a i) x).card:ℝ) ((nbr (stage D σ X a i) y).card:ℝ)
      with l|l
    · exact force_sum_aux hn big pro x y hx hy _ _ (d x) (d y) ex ey l ((mn x hx).trans (d x))
    · rw [add_comm (↑(nbr (stage D σ X a i) x).card : ℝ)]
      exact force_sum_aux hn big pro y x hy hx _ _ (d y) (d x) ey ex l ((mn y hy).trans (d y))
  linarith

end Ranks


section Deterministic
variable {P K G D H F : Graph n} {σ : Equiv.Perm (V n)} {X : Finset (V n)}
    {a p ε δ : ℝ} {j r m : ℕ}

lemma count_conflict (hn : 3 ≤ n) (ha : 0 < a) (hd : 0 < δ)
    (gap : amp a (3^j) * δ < a^2/4) (rr : (r:ℝ) ≤ a*n)
    (rr' : a*n < (r:ℝ)+1) (size : (m:ℝ)+10 ≤ a*n)
    (mc : 4*3^j ≤ m) (rounds : 2 ≤ (j:ℝ)*a)
    (xs : (X.card:ℝ) ≤ a*n/2)
    {L : List (V n)} {x y : V n} (sl : Span L x y)
    (expands : Expands K r) (no : ¬tour (line L ⊔ K))
    (hdD : D = allowed (line L) K (start r) m δ)
    (pro : Profile D σ X a) (mn : ∀ z ∉ X, 100*a*n ≤ ((nbr D z).card:ℝ)) : False := by
  have z : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : 1 ≤ a*n := by linarith [show (0:ℝ) ≤ m by positivity]
  have hB : ((start r + m:ℕ):ℝ) ≤ 15*a*n := by
    unfold start
    push_cast
    linarith
  let O := stage D σ X a
  have tree : Tree O a (start r+m) := tower hn ha big (by linarith) pro mn _ hB
  have low := seed_bound hn expands sl (stage_last D σ X rounds)
  have hO : O 0 ≤ allowed (line L) K (start r) m δ := (stage_zero D σ X a).trans_eq hdD
  have thin : Thin (line L) := line_deg sl.nd
  have high := count_bound hn thin no ha hd hO tree (3^j) 0 [j] (by omega) (by simp [cost])
  rw [Nat.add_zero,List.length_singleton] at high
  have xx : X.card ≤ r+1 := by
    have u : (X.card:ℝ) ≤ ((r+1:ℕ):ℝ) := by push_cast; linarith
    exact_mod_cast u
  have hsq : (a*(n:ℝ)/2)^2 ≤ ((↑(r+1-X.card:ℕ):ℝ))^2 := by
    rw [Nat.cast_sub xx,Nat.cast_add,Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have comp := hsq.trans ((Nat.cast_pow _ _).symm.le.trans (Nat.cast_le.mpr low))
  have q := comp.trans high
  have v := mul_lt_mul_of_pos_right gap (by positivity : 0 < (n:ℝ)^2)
  norm_num only [Nat.reduceAdd] at q
  linarith only [q,v]

-- The order of P is coded by a function on Fin n. The only graph that
-- must be specified alongside this function is the sparse subgraph K.
-- The same degree estimate then applies to every compatible deletion H.
def Predictable (G : Graph n) (p a δ : ℝ) (r m : ℕ) (lim : ℝ) :=
  ∀ (K : Graph n), K ≤ G → (K.edgeSet.ncard : ℝ) ≤ lim →
    ∀ f : V n → V n, ∀ H : Graph n, G \ H ≤ allowed (line (List.ofFn f)) K (start r) m δ →
      ∃ X : Finset (V n), (X.card:ℝ) ≤ a*n/2 ∧
        Accurate (allowed (line (List.ofFn f)) K (start r) m δ) H p a X

set_option maxHeartbeats 800000 in
lemma deterministic (hn : 3 ≤ n) (ha : 0 < a) (hd : 0 < δ) (hp : 0 < p)
    (gap : amp a (3^j) * δ < a^2/4) (rr : (r:ℝ) ≤ a*n)
    (rr' : a*n < (r:ℝ)+1) (size : (m:ℝ)+10 ≤ a*n)
    (mc : 4*3^j ≤ m) (rounds : 2 ≤ (j:ℝ)*a) (eps : 1000*a ≤ ε)
    {lim : ℝ} (pred : Predictable G p a δ r m lim)
    (o : Ordered H p ε σ) (init : F ≤ G \ H) (ex : Expands F r)
    (bound : (F.edgeSet.ncard:ℝ) + fee m / δ * n ≤ lim) :
    (G \ H).IsHamiltonian := by
  by_contra fail
  obtain ⟨L,x,y,sl,no⟩ := get_base hn fail
  obtain ⟨K,fk,kg,fit,bnd⟩ := core (by omega) (line_deg sl.nd) hd init (start r) m
  obtain ⟨f,hf⟩ := span_code sl
  have estimate := pred K (kg.trans sdiff_le) (bnd.trans bound) f
  rw [← hf] at estimate
  obtain ⟨X,xs,acc⟩ := estimate H fit
  have big : 1 < ε*n := by
    have d := mul_le_mul_of_nonneg_right eps (by positivity : (0:ℝ) ≤ n)
    linarith [show (0:ℝ) ≤ m by positivity]
  have noK : ¬tour (line L ⊔ K) := fun t => no (t.inc (sup_le le_sup_right (kg.trans le_sup_left)))
  refine count_conflict hn ha hd gap rr rr' size mc rounds xs sl (ex.up fk) noK rfl
    (profile hp eps o acc ha) ?_
  · intro z hz
    have b := (acc z hz).trans (cap hn hp big o z)
    rw [← sub_mul] at b
    have d := le_of_mul_le_mul_right b hp
    linarith [mul_le_mul_of_nonneg_right eps (by positivity : (0:ℝ) ≤ n),
      show 0 < a*n by positivity]


end Deterministic

end Shifted

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
namespace CoinGraph
open SimpleGraph Finset
open scoped Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := (⊤ : Graph n).edgeSet
variable {n : ℕ}

def bit (G : Graph n) (e : Edge n) : Bool := decide (e.val ∈ G.edgeSet)
def weight (x : ℝ) (G : Graph n) : ℝ :=
  x ^ G.edgeSet.ncard * (1-x) ^ (n.choose 2 - G.edgeSet.ncard)

theorem complete (G : Graph n) : G.edgeSet ⊆ (⊤ : Graph n).edgeSet :=
  edgeSet_subset_edgeSet.mpr le_top

theorem bit_inj : Function.Injective (bit (n := n)) := by
  intro G K h
  apply edgeSet_injective
  ext e
  by_cases he : e ∈ (⊤ : Graph n).edgeSet
  · have a := congrFun h ⟨e,he⟩
    simpa [bit] using a
  · exact iff_of_false (fun a => he (complete G a)) (fun a => he (complete K a))

def encode : Graph n ≃ (Edge n → Bool) :=
  Equiv.ofBijective bit ⟨bit_inj, by
    intro x
    refine ⟨fromEdgeSet {e | ∃ h : e ∈ (⊤ : Graph n).edgeSet, x ⟨e,h⟩ = true}, ?_⟩
    funext e
    have nd := (⊤ : Graph n).edgeSet_subset_compl_diagSet e.property
    apply Bool.eq_iff_iff.mpr
    simp [bit,edgeSet_fromEdgeSet,show ¬ e.val.IsDiag from nd]⟩

theorem filter_card (S : Set (Sym2 (Fin n))) [DecidablePred (· ∈ S)] (h : S ⊆ (⊤ : Graph n).edgeSet) :
    (univ.filter fun e : Edge n => e.val ∈ S).card = S.ncard := by
  let f : S → Edge n := fun e => ⟨e.val,h e.property⟩
  let u : S ↪ Edge n := ⟨f,fun a b he => Subtype.ext (congrArg (fun z : Edge n => z.val) he)⟩
  have eq : (univ.filter fun e : Edge n => e.val ∈ S) = univ.map u := by
    ext e
    rw [mem_filter,Finset.mem_map]
    exact ⟨fun h => ⟨⟨e.val,h.2⟩,mem_univ _,Subtype.ext rfl⟩,
      by rintro ⟨y,_,rfl⟩; exact ⟨mem_univ _,y.property⟩⟩
  rw [eq,card_map,card_univ,Set.fintypeCard_eq_ncard]

theorem factor (x : ℝ) (G : Graph n) :
    weight x G = ∏ e : Edge n, if bit G e then x else 1-x := by
  simp only [bit,decide_eq_true_eq]
  rw [prod_ite,prod_const,prod_const]
  have h := card_filter_add_card_filter_not (s := univ) (fun e : Edge n => e.val ∈ G.edgeSet)
  have he : Fintype.card (Edge n) = n.choose 2 := by
    rw [← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [card_univ,he] at h
  unfold weight
  rw [← h, ← filter_card G.edgeSet (complete G),Nat.add_sub_cancel_left]

theorem expectation (x : ℝ) (f : Edge n → Bool → ℝ) :
    (∑ G : Graph n, weight x G * ∏ e : Edge n, f e (bit G e)) =
      ∏ e : Edge n, (x * f e true + (1-x) * f e false) := by
  let g := fun (e : Edge n) (b : Bool) => (if b then x else 1-x) * f e b
  have a := Fintype.prod_sum (κ := fun _ : Edge n => Bool) g
  rw [← (encode (n := n)).sum_comp (fun y => ∏ e, g e (y e))] at a
  simp only [Fintype.sum_bool,g,↓reduceIte,Bool.false_eq_true] at a
  rw [a]
  apply sum_congr rfl
  intro G _
  rw [factor,← Finset.prod_mul_distrib]
  rfl

theorem normalized (n : ℕ) (x : ℝ) : ∑ G : Graph n, weight x G = 1 := by
  simpa using expectation x (fun (_ : Edge n) _ => 1)
open Filter Real

theorem deg_count (H : Graph n) (v : Fin n) :
    (univ.filter fun e : Edge n => e.val ∈ H.incidenceSet v).card =
      (H.neighborSet v).ncard := by
  rw [filter_card _ ((H.incidenceSet_subset v).trans (complete H))]
  exact Set.ncard_congr' (H.incidenceSetEquivNeighborSet v)

theorem deg_prod (H : Graph n) (v : Fin n) (x : ℝ) :
    (∏ e : Edge n, if e.val ∈ H.incidenceSet v then x else 1) = x ^ (H.neighborSet v).ncard := by
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one,deg_count]

theorem mgf (H : Graph n) (v : Fin n) (t a : ℝ) :
    (∑ K : Graph n, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a)) =
      (1 + t * (exp a - 1)) ^ (H.neighborSet v).ncard := by
  let f := fun (e : Edge n) (b : Bool) =>
    if e.val ∈ H.incidenceSet v ∧ b = true then exp a else 1
  calc
    _ = ∑ K : Graph n, weight t K * ∏ e : Edge n, f e (bit K e) := by
      apply sum_congr rfl
      intro K _
      rw [exp_nat_mul,← deg_prod]
      congr 1
      apply prod_congr rfl
      intro e _
      simp only [f,bit,decide_eq_true_eq]
      split <;> split <;> try rfl
      all_goals
        simp only [incidenceSet,Set.mem_ofPred,edgeSet_inf,Set.mem_inter_iff] at *
        tauto
    _ = _ := by
      rw [expectation,← deg_prod]
      apply prod_congr rfl
      intro e _
      by_cases h : e.val ∈ H.incidenceSet v <;> simp [f,h]
      ring

theorem nonneg (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (K : Graph n) :
    0 ≤ weight t K := mul_nonneg (pow_nonneg ht _) (pow_nonneg (sub_nonneg.mpr ht1) _)

theorem tail (H : Graph n) (v : Fin n) (t a δ L : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hd : 0 < δ)
    (expBound : exp a - 1 ≤ a*(1+δ/2))
    (cap : ((H.neighborSet v).ncard:ℝ) * t ≤ L)
    (large : 2*log n ≤ a*δ/2 * L) (hn : 0 < (n:ℝ)) :
    (∑ K ∈ (univ : Finset (Graph n)).filter (fun K =>
      ¬ ((((H ⊓ K).neighborSet v).ncard:ℝ) ≤ ((H.neighborSet v).ncard:ℝ)*t + δ*L)),
      weight t K) ≤ 1 / (n:ℝ)^2 := by
  let d := (H.neighborSet v).ncard
  let A := (d:ℝ) * (t * (exp a - 1))
  let T := ((d:ℝ) * t + δ*L)*a
  let B := (univ : Finset (Graph n)).filter (fun K =>
      ¬ ((((H ⊓ K).neighborSet v).ncard:ℝ) ≤ (d:ℝ)*t + δ*L))
  have gap : A + 2*log n ≤ T := by
    unfold A T
    have mul := mul_le_mul_of_nonneg_left expBound (show 0 ≤ (d:ℝ)*t by positivity)
    have slack := mul_le_mul_of_nonneg_left cap (show 0 ≤ a*δ/2 by positivity)
    linarith only [mul,slack,large]
  have major : (∑ K ∈ B, weight t K) * exp T ≤ exp A := by
    calc
      _ ≤ ∑ K ∈ B, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a) := by
        rw [sum_mul]
        apply sum_le_sum
        intro K hK
        have hK' := (mem_filter.mp hK).2
        exact mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge hK') ha.le)) (nonneg t ht ht1 K)
      _ ≤ ∑ K : Graph n, weight t K * exp ((((H ⊓ K).neighborSet v).ncard:ℝ) * a) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B)
          (fun K _ _ => mul_nonneg (nonneg t ht ht1 K) (exp_pos _).le)
      _ ≤ _ := by
        rw [mgf]
        unfold A
        rw [exp_nat_mul]
        refine pow_le_pow_left₀ ?_ ?_ d
        · have u := sub_nonneg.mpr (show 1 ≤ exp a by simpa using exp_le_exp.mpr ha.le)
          exact add_nonneg zero_le_one (mul_nonneg ht u)
        · rw [add_comm]
          exact Real.add_one_le_exp _
  have gap' := exp_le_exp.mpr gap
  rw [exp_add,two_mul,exp_add,exp_log hn] at gap'
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  apply le_of_mul_le_mul_right _ (exp_pos A)
  change (∑ K ∈ B, weight t K) * (n:ℝ)^2 * exp A ≤ 1 * exp A
  rw [one_mul,mul_assoc,pow_two,mul_comm ((n:ℝ)*n)]
  exact (mul_le_mul_of_nonneg_left gap' (sum_nonneg fun K _ => nonneg t ht ht1 K)).trans major

theorem simultaneous (P : Graph n → Fin n → Prop) [∀ K, DecidablePred (P K)]
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hn : 2 ≤ (n:ℝ))
    (small : ∀ v, (∑ K ∈ univ.filter (fun K => ¬ P K v), weight t K) ≤ 1 / (n:ℝ)^2) :
    1 - 1/(n:ℝ) ≤ ∑ K ∈ univ.filter (fun K => ∀ v, P K v), weight t K := by
  have split := sum_filter_add_sum_filter_not univ (fun K => ∀ v, P K v) (weight (n := n) t)
  rw [normalized] at split
  have h : (∑ K ∈ univ.filter (fun K => ¬ ∀ v, P K v), weight t K) ≤ 1/(n:ℝ) := by
    calc
      _ ≤ ∑ v : Fin n, ∑ K ∈ univ.filter (fun K => ¬ P K v), weight t K := by
        simp only [sum_filter]
        rw [sum_comm (s := (univ : Finset (Fin n)))]
        apply sum_le_sum
        intro K _
        have nn (v : Fin n) : 0 ≤ if ¬ P K v then weight t K else 0 := by
          split
          · exact nonneg t ht ht1 K
          · exact le_rfl
        split
        · rename_i h
          obtain ⟨v,hv⟩ := not_forall.mp h
          have a := single_le_sum (f := fun v => if ¬ P K v then weight t K else 0)
            (fun v _ => nn v) (mem_univ v)
          rwa [if_pos hv] at a
        · exact sum_nonneg fun v _ => nn v
      _ ≤ ∑ _v : Fin n, 1 / (n:ℝ)^2 := sum_le_sum (fun v _ => small v)
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hn0 : 0 < (n:ℝ) := by linarith
        field_simp
        exact le_rfl
  linarith
end
end CoinGraph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)

namespace CoinGraph
open Real
theorem sample :
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ C ≥ M,
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 →
      let q := C * log (n:ℝ) / (n:ℝ)
      q ≤ p → ∀ H : Graph n,
      (∀ v, ((H.neighborSet v).ncard:ℝ) ≤ n*p) →
      let t := q/p
      1 - 1/(n:ℝ) ≤ ∑ K ∈ (univ : Finset (Graph n)).filter (fun K =>
        ∀ v, (((H ⊓ K).neighborSet v).ncard:ℝ) ≤
          ((H.neighborSet v).ncard:ℝ) * t + δ*n*q), weight t K := by
  intro δ hd
  let a := δ / (δ + 2)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_one (by linarith : 0 < δ+2)).mpr (by linarith)
  have expBound : exp a - 1 ≤ a*(1+δ/2) := by
    have e := exp_bound_div_one_sub_of_interval ha.le ha1
    have eq : 1 / (1 - a) = a*(1+δ/2) + 1 := by
      rw [div_eq_iff (by linarith : 1-a ≠ 0)]
      unfold a
      field_simp
      ring
    linarith
  refine ⟨4/(a*δ),by positivity,?_⟩
  intro C hc
  have hc0 : 0 < C := lt_of_lt_of_le (by positivity) hc
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro p hp hp1 q hqp H hH t
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl := log_nonneg (by linarith : (1:ℝ) ≤ n)
  have ht : 0 ≤ t := div_nonneg (div_nonneg (mul_nonneg hc0.le hl) hn0.le) hp.le
  have ht1 : t ≤ 1 := (div_le_one hp).mpr hqp
  have big : 2 * log n ≤ a*δ/2*((n:ℝ)*q) := by
    have u := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < a*δ)).mp hc) hl
    unfold q
    rw [mul_div_cancel₀ _ hn0.ne']
    linarith
  let P := fun (K : Graph n) (v : Fin n) =>
    (((H ⊓ K).neighborSet v).ncard:ℝ) ≤ ((H.neighborSet v).ncard:ℝ)*t + δ*n*q
  refine simultaneous P t ht ht1 hn2 ?_
  intro v
  have cap : ((H.neighborSet v).ncard:ℝ)*t ≤ (n:ℝ)*q := by
    refine (mul_le_mul_of_nonneg_right (hH v) ht).trans ?_
    rw [mul_assoc,show p*t=q from mul_div_cancel₀ _ hp.ne']
  have a' := tail H v t a δ ((n:ℝ)*q) ht ht1 ha hd expBound cap big hn0
  rw [← mul_assoc δ] at a'
  exact a'

end CoinGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H3.lean (via LTS Wiki)
namespace GraphThin
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

abbrev G (n : ℕ) := SimpleGraph (Fin n)
abbrev Index (n : ℕ) := (⊤ : G n).edgeSet

def code (g : G n) (e : Index n) : Bool := decide (e.val ∈ g.edgeSet)

lemma mem_code (g : G n) (e : Index n) :
    code g e = true ↔ e.val ∈ g.edgeSet := by simp [code]

lemma code_inj : Function.Injective (code (n:=n)) := by
  intro g h eq
  apply edgeSet_injective
  ext x
  by_cases hx : x ∈ (⊤ : G n).edgeSet
  · exact (mem_code g ⟨x,hx⟩).symm.trans (eq ▸ mem_code h ⟨x,hx⟩)
  · exact ⟨fun hm => (hx (edgeSet_mono le_top hm)).elim,
      fun hm => (hx (edgeSet_mono le_top hm)).elim⟩

lemma code_surj : Function.Surjective (code (n:=n)) := by
  intro f
  let s := {x | ∃ e : Index n, e.val = x ∧ f e = true}
  refine ⟨fromEdgeSet s, ?_⟩
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [mem_code,edgeSet_fromEdgeSet]
  have h := edgeSet_subset_compl_diagSet (⊤ : G n) e.property
  constructor
  · rintro ⟨⟨a,ha,hm⟩,_⟩
    exact (show a = e from Subtype.ext ha) ▸ hm
  · exact fun he => ⟨⟨e,rfl,he⟩,h⟩

def graphs (n : ℕ) : G n ≃ (Index n → Bool) := Equiv.ofBijective code ⟨code_inj,code_surj⟩
def pairs (n : ℕ) : (G n × G n) ≃ (Index n → Bool × Bool) :=
  ((graphs n).prodCongr (graphs n)).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ => Bool) (fun _ => Bool)).symm

def atom (p : ℝ) (i : Bool) : ℝ := if i then p else 1-p
def mass (p : ℝ) (g : G n) :=
  p ^ g.edgeSet.ncard * (1-p) ^ (n.choose 2 - g.edgeSet.ncard)

lemma factor (p : ℝ) (g : G n) : mass p g = ∏ e, atom p (code g e) := by
  let P (e : Index n) := code g e = true
  have t : (univ.filter P).card = g.edgeSet.ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact ⟨fun e => ⟨e.val.val, (mem_code _ _).mp e.property⟩,
      fun e => ⟨⟨e.val,edgeSet_mono le_top e.property⟩,(mem_code g _).mpr e.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have all : (univ : Finset (Index n)).card = n.choose 2 := by
    rw [card_univ,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [t,all] at h
  have f : (univ.filter (fun e => ¬ P e)).card = n.choose 2 - g.edgeSet.ncard := by omega
  change _ = ∏ e, if P e then p else 1-p
  rw [prod_ite,prod_const,prod_const,t,f]
  rfl

lemma norm (n : ℕ) (p : ℝ) : ∑ g : G n, mass p g = 1 := by
  calc
    _ = ∑ f : Index n → Bool, ∏ e, atom p (f e) := by
      rw [← Equiv.sum_comp (graphs n)]
      exact sum_congr rfl fun g _ => factor p g
    _ = ∏ _e : Index n, ∑ i : Bool, atom p i := (Fintype.prod_sum
      (κ := fun _ : Index n => Bool) (fun _ i => atom p i)).symm
    _ = 1 := by simp [atom]

def localMass (p t : ℝ) (v : Bool) (z : Bool × Bool) :=
  if (z.1 && z.2) = v then atom p z.1 * atom t z.2 else 0

lemma local_sum (p t : ℝ) (v : Bool) :
    ∑ z : Bool × Bool, localMass p t v z = atom (p*t) v := by
  cases v <;> simp [Fintype.sum_prod_type, localMass,atom]
  ring

lemma fiber (p t : ℝ) (h : G n) :
    (∑ z : G n × G n, if z.1 ⊓ z.2 = h then mass p z.1 * mass t z.2 else 0) =
      mass (p*t) h := by
  have inf (g k : G n) (e : Index n) : (code g e && code k e) = code (g ⊓ k) e := by
    apply Bool.eq_iff_iff.mpr
    simp [mem_code,edgeSet_inf]
  rw [factor]
  simp_rw [← local_sum]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (pairs n)]
  refine sum_congr rfl ?_
  rintro ⟨g,k⟩ _
  change (if g ⊓ k = h then mass p g * mass t k else 0) =
    ∏ e, if (code g e && code k e) = code h e then atom p (code g e) * atom t (code k e) else 0
  simp_rw [inf]
  rw [Fintype.prod_ite_zero,prod_mul_distrib,← factor,← factor]
  simp only [← funext_iff,code_inj.eq_iff]

lemma thin (p t : ℝ) (b : G n → Prop) [DecidablePred b] :
    (∑ g, mass p g * ∑ k ∈ univ.filter (fun k => b (g ⊓ k)), mass t k) =
        ∑ h ∈ univ.filter b, mass (p*t) h := by
  simp_rw [← fiber p t]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [sum_ite_eq, mul_ite]

end GraphThin
namespace Shifted
open Real
open CoinGraph (weight bit)
variable {n : ℕ}


def mass (p : ℝ) (A : Graph n → Prop) : ℝ :=
  ∑ G ∈ (univ : Finset (Graph n)).filter A, weight p G

-- Event sums can carry a classical decision procedure even for a
-- conjunction. Keep that procedure as an ordinary implicit argument.
lemma filter_test {α : Type} {p : α → Prop} {d : DecidablePred p}
    {s : Finset α} {x : α} : x ∈ @Finset.filter α p d s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p d s x

section Mass
variable {p : ℝ} {A B : Graph n → Prop}

lemma wpos (hp : p ∈ Set.Icc (0:ℝ) 1) (G : Graph n) : 0 ≤ weight p G :=
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  CoinGraph.nonneg _ hp.1 hp.2 _

lemma mass_pos (hp : p ∈ Set.Icc (0:ℝ) 1) (A : Graph n → Prop) : 0 ≤ mass p A :=
  sum_nonneg fun G _ => wpos hp G

lemma mass_mono (hp : p ∈ Set.Icc (0:ℝ) 1) (ab : ∀ G, A G → B G) :
    mass p A ≤ mass p B :=
  sum_le_sum_of_subset_of_nonneg (fun G h => mem_filter.mpr ⟨mem_univ _,ab G (mem_filter.mp h).2⟩)
    (fun G _ _ => wpos hp G)

lemma mass_compl (p : ℝ) (A : Graph n → Prop) :
    mass p A + mass p (fun G => ¬A G) = 1 := by
  unfold mass
  simp only [sum_filter]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  rw [← sum_add_distrib,← CoinGraph.normalized n p]
  apply sum_congr rfl
  intro G _
  by_cases h : A G <;> simp [h]

lemma mass_or (hp : p ∈ Set.Icc (0:ℝ) 1) (A B : Graph n → Prop) :
    mass p (fun G => A G ∨ B G) ≤ mass p A + mass p B := by
  unfold mass
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro G _
  have h := wpos hp G
  by_cases a : A G <;> by_cases b : B G <;> simp [a,b,h]

lemma cover_mass {ι : Type} (hp : p ∈ Set.Icc (0:ℝ) 1) (A : Graph n → Prop)
    (S : Finset ι) (f : ι → Graph n → Prop) (cov : ∀ G, A G → ∃ i ∈ S, f i G) :
    mass p A ≤ ∑ i ∈ S, mass p (f i) := by
  simp only [mass,sum_filter]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro G _
  have nn (i : ι) : 0 ≤ if f i G then weight p G else 0 := by split; exact wpos hp G; exact le_rfl
  split
  · rename_i h
    obtain ⟨i,hi,yes⟩ := cov G h
    have a := single_le_sum (f := fun i => if f i G then weight p G else 0)
      (fun i _ => nn i) hi
    rwa [if_pos yes] at a
  · exact sum_nonneg fun i _ => nn i

lemma mass_thin (p t : ℝ) (A : Graph n → Prop) :
    (∑ G : Graph n, weight p G * mass t (fun K => A (G ⊓ K))) = mass (p*t) A := by
  unfold mass
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H3.lean (via LTS Wiki)
  convert GraphThin.thin (n := n) p t A using 1 <;> simp only [sum_filter,CoinGraph.weight,GraphThin.mass]

end Mass

abbrev E (n : ℕ) := CoinGraph.Edge n

def total (Q : Graph n) (S : Finset (V n)) : ℝ := ∑ v ∈ S, deg Q v

-- Each unordered edge contributes zero, one or two to the degree sum.
def hits (Q : Graph n) (S : Finset (V n)) (e : E n) : ℝ :=
  (S.filter fun v => e.val ∈ Q.incidenceSet v).card

section Hits
variable {G H K Q : Graph n} {S : Finset (V n)} {e : E n} {p u : ℝ}

lemma hits_two (Q : Graph n) (S : Finset (V n)) (e : E n) :
    hits Q S e ≤ 2 := by
  have h : (S.filter fun v => e.val ∈ Q.incidenceSet v) ⊆ e.val.toFinset := by
    intro v hv
    exact Sym2.mem_toFinset.mpr (mem_filter.mp hv).2.2
  have := card_le_card h
  rw [Sym2.card_toFinset] at this
  unfold hits
  exact_mod_cast (this.trans (by split <;> decide : (if e.val.IsDiag then 1 else 2) ≤ 2))

lemma total_eq (Q : Graph n) (S : Finset (V n)) :
    total Q S = ∑ e : E n, hits Q S e := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  simp only [total,deg,hits,← CoinGraph.deg_count,← sum_boole]
  rw [sum_comm]

lemma total_bound (Q : Graph n) (S : Finset (V n)) :
    total Q S ≤ (S.card:ℝ)*n := by
  have h (v : V n) : deg Q v ≤ n := by
    unfold deg
    rw [← nbr_card]
    exact Nat.cast_le.mpr (by simpa [V] using card_le_univ (nbr Q v))
  simpa only [total,sum_const,nsmul_eq_mul] using sum_le_sum (s := S) (fun v _ => h v)

lemma hits_bit (Q G : Graph n) (S : Finset (V n)) (e : E n) :
    hits (G ⊓ Q) S e = if bit G e then hits Q S e else 0 := by
  by_cases h : e.val ∈ G.edgeSet
  · rw [if_pos (show bit G e = true by simp [bit,h])]
    unfold hits
    refine congrArg (fun T : Finset (V n) => (T.card:ℝ)) ?_
    have agree (p q : V n → Prop) (d : DecidablePred p) (f : DecidablePred q)
        (eq : ∀ v, p v ↔ q v) : @Finset.filter _ p d S = @Finset.filter _ q f S := by
      have same : p = q := funext fun v => propext (eq v)
      subst q
      rw [Subsingleton.elim d f]
    refine agree _ _ _ _ ?_
    intro v
    simp only [incidenceSet,Set.mem_ofPred,edgeSet_inf,Set.mem_inter_iff,h,true_and]
  · simp [bit,hits,incidenceSet,edgeSet_inf,h]

lemma bit_count (K : Graph n) (p : ℝ) :
    (∏ e : E n, if bit K e then p else 1) = p ^ K.edgeSet.ncard := by
  simp only [bit,decide_eq_true_eq]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one,
      CoinGraph.filter_card _ (CoinGraph.complete K)]

-- The negative exponential moment vanishes when a prescribed edge is
-- absent. This gives a factor of p for each edge of K in low_probability.
def tilt (K Q : Graph n) (S : Finset (V n)) (u : ℝ) (e : E n) (b : Bool) : ℝ :=
  if b then exp (-u * hits Q S e) else if bit K e then 0 else 1

lemma tilt_prod (le : K ≤ G) (Q : Graph n) (S : Finset (V n)) (u : ℝ) :
    (∏ e : E n, tilt K Q S u e (bit G e)) = exp (-u * total (G ⊓ Q) S) := by
  rw [total_eq,mul_sum,Real.exp_sum]
  apply prod_congr rfl
  intro e _
  rw [hits_bit]
  by_cases h : e.val ∈ G.edgeSet
  · simp [tilt,bit,h]
  · have hk : e.val ∉ K.edgeSet := fun hh => h (edgeSet_mono le hh)
    simp [tilt,bit,h,hk]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H1.R1.H1.lean (via LTS Wiki)
lemma exp_quad (x : ℝ) (hx : 0 ≤ x) : exp (-x) - 1 ≤ -x + x^2 := by
  have h1 : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  have h2 : exp (-x) ≤ 1 / (1 + x) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : 1 / (1 + x) ≤ 1 - x + x^2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  linarith

lemma tilt_one (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (K Q : Graph n) (S : Finset (V n)) (e : E n) :
    p * tilt K Q S u e true + (1-p) * tilt K Q S u e false ≤
      (if bit K e then p else 1) * exp (p*(-u+2*u^2)*hits Q S e) := by
  let c := hits Q S e
  have h0 := hp.1
  have h1 := hp.2
  have z : 0 ≤ c := by unfold c hits; positivity
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H1.R1.H1.lean (via LTS Wiki)
  have w := exp_quad (u*c) (by positivity)
  have a : exp (-(u*c)) - 1 ≤ (-u+2*u^2)*c := by
    have b := mul_le_mul_of_nonneg_left (hits_two Q S e) (show 0 ≤ u^2*c by positivity)
    change u^2*c*c ≤ _ at b
    linarith only [w,b]
  have b : exp (-u*c) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) z)
  have d : p * exp (-u*c) + (1-p) ≤ exp (p*(-u+2*u^2)*c) := by
    rw [neg_mul]
    linarith only [mul_le_mul_of_nonneg_left a h0, add_one_le_exp (p*(-u+2*u^2)*c)]
  simp only [tilt,↓reduceIte,Bool.false_eq_true]
  split
  · rw [mul_zero,add_zero]
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr b)] :
      exp (-u*c) ≤ p * exp (-u*c) + (1-p)) d
  · simpa [c] using d


lemma tilt_nonneg (K Q : Graph n) (S : Finset (V n)) (u : ℝ) (e : E n) (b : Bool) :
    0 ≤ tilt K Q S u e b := by
  unfold tilt
  split_ifs <;> positivity

lemma product_est (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (K Q : Graph n) (S : Finset (V n)) :
    (∑ G : Graph n, weight p G * ∏ e : E n, tilt K Q S u e (bit G e)) ≤
      p ^ K.edgeSet.ncard * exp (p*(-u+2*u^2)*total Q S) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  rw [CoinGraph.expectation,← bit_count,total_eq,mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro e _
    exact add_nonneg (mul_nonneg hp.1 (tilt_nonneg ..))
      (mul_nonneg (sub_nonneg.mpr hp.2) (tilt_nonneg ..))
  · exact fun e _ => tilt_one hp hu K Q S e

def shortfall (p u : ℝ) (k : ℕ) (Q : Graph n) (S : Finset (V n)) (G : Graph n) : Prop :=
  total (G ⊓ Q) S < p * total Q S - 4*u*k*n*p

set_option maxHeartbeats 600000 in
lemma low_probability (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (K Q : Graph n) (S : Finset (V n)) (k : ℕ) (hs : S.card ≤ k) :
    mass p (fun G => K ≤ G ∧ shortfall p u k Q S G) ≤
      p ^ K.edgeSet.ncard * exp (-(u^2*k*n*p)) := by
  let T := -u * (p * total Q S - 4*u*k*n*p)
  let A := @Finset.filter (Graph n) (fun G => K ≤ G ∧ shortfall p u k Q S G)
    (fun _ => Classical.propDecidable _) univ
  have p0 := hp.1
  have hsum : total Q S ≤ (k:ℝ)*n :=
    (total_bound _ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  have step : p*(-u+2*u^2)*total Q S ≤ -(u^2*k*n*p) + T := by
    have d := mul_le_mul_of_nonneg_left hsum (show 0 ≤ p*u^2 by positivity)
    have z : 0 ≤ p*u^2*(k*n) := by positivity
    unfold T
    linarith only [d,z]
  apply le_of_mul_le_mul_right _ (exp_pos T)
  change (∑ G ∈ A, weight p G) * _ ≤ _
  calc
    _ ≤ ∑ G ∈ A, weight p G * ∏ e : E n, tilt K Q S u e (bit G e) := by
      rw [sum_mul]
      apply sum_le_sum
      intro G hG
      obtain ⟨kg,low⟩ := (filter_test.mp hG).2
      rw [tilt_prod kg]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt low) (by linarith : -u ≤ 0))) (wpos hp G)
    _ ≤ ∑ G : Graph n, weight p G * ∏ e : E n, tilt K Q S u e (bit G e) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun G _ _ => mul_nonneg (wpos hp G) (prod_nonneg (fun _ _ => tilt_nonneg ..)))
    _ ≤ _ := by
      rw [mul_assoc (p ^ K.edgeSet.ncard),← exp_add]
      exact (product_est hp hu K Q S).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr step) (by positivity))

lemma low_free (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    (Q : Graph n) (S : Finset (V n)) (k : ℕ) (hs : S.card ≤ k) :
    mass p (shortfall p u k Q S) ≤ exp (-(u^2*k*n*p)) := by
  have d := low_probability hp hu ⊥ Q S k hs
  have e : (⊥ : Graph n).edgeSet.ncard = 0 := by simp
  simpa [e] using d

lemma generating (n : ℕ) (z : ℝ) :
    (∑ K : Graph n, z^K.edgeSet.ncard) = (1+z)^(n.choose 2) := by
  let f := fun (_ : E n) (b : Bool) => if b then z else 1
  have h := Fintype.prod_sum (κ := fun _ : E n => Bool) f
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  rw [← (CoinGraph.encode (n := n)).sum_comp (fun y => ∏ e, f e (y e))] at h
  have hn : Fintype.card (E n) = n.choose 2 := by
    rw [← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  calc
    _ = ∑ K : Graph n, ∏ e : E n, f e (CoinGraph.encode K e) := by
      apply sum_congr rfl
      intro K _
      exact (bit_count K z).symm
    _ = _ := by
      rw [← h]
      simp only [Fintype.sum_bool,f,Bool.false_eq_true,↓reduceIte,prod_const,card_univ,hn,add_comm]

lemma gen_bound {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (∑ K : Graph n, z^K.edgeSet.ncard) ≤ exp (z*n*n) := by
  rw [generating]
  have h : 1+z ≤ exp z := by linarith [Real.add_one_le_exp z]
  refine (pow_le_pow_left₀ (by positivity) h (n.choose 2)).trans ?_
  rw [← Real.exp_nat_mul,exp_le_exp]
  have le : ((n.choose 2:ℕ):ℝ) ≤ (n:ℝ)*n := by
    exact_mod_cast (by rw [← sq]; exact Nat.choose_le_pow _ _ : n.choose 2 ≤ n*n)
  linarith only [mul_le_mul_of_nonneg_right le hz]

end Hits


section Cuts
variable {G H D : Graph n} {p q a : ℝ} {r : ℕ}

def outside (T : Finset (V n)) : Graph n :=
  fromRel fun _ y => y ∉ T

def Room (G : Graph n) (q a : ℝ) (r : ℕ) :=
  ∀ S T : Finset (V n), 0 < S.card → S.card ≤ r → T.card = 4*S.card →
    ¬shortfall q a S.card (outside T) S G

lemma deg_of_adj (v : V n) (h : ∀ w, G.Adj v w → H.Adj v w) :
    deg G v ≤ deg H v :=
  Nat.cast_le.mpr (Set.ncard_le_ncard (show G.neighborSet v ⊆ H.neighborSet v from
    fun w hw => h w hw))

lemma outside_deg (T : Finset (V n)) {v : V n} (hv : v ∈ T) :
    (n:ℝ) - T.card ≤ deg (outside T) v := by
  have sub : Tᶜ ⊆ nbr (outside T) v := by
    intro w hw
    have h := mem_compl.mp hw
    exact nbr_mem.mpr ((fromRel_adj _ _ _).mpr ⟨fun e => h (e ▸ hv),Or.inl h⟩)
  have t := card_le_card sub
  rw [card_compl,Fintype.card_fin,nbr_card] at t
  have u : n ≤ ((outside T).neighborSet v).ncard + T.card := by omega
  exact sub_le_iff_le_add.mpr (by unfold deg; exact_mod_cast u)

lemma room_expands (space : Room G q a r) (hq : 0 < q) (ha : 0 < a)
    (hr : (r:ℝ) ≤ a*n) (h4 : 4*r ≤ n)
    (small : ∀ v, deg H v ≤ (1-20*a)*n*q) :
    Expands (G \ H) r := by
  intro S hs hsr
  by_contra! bad
  have few : (S ∪ spread (G \ H) S).card ≤ 4*S.card :=
    (card_union_le _ _).trans (by omega)
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) few
    (by rw [card_univ,Fintype.card_fin]; omega)
  have lower : (S.card:ℝ) * (n - (T.card:ℝ)) ≤ total (outside T) S := by
    simpa only [total,sum_const,nsmul_eq_mul] using sum_le_sum (s := S) (fun v hv =>
      outside_deg T (sub (mem_union_left _ hv)))
  have upper : total (G ⊓ outside T) S ≤ (S.card:ℝ)*((1-20*a)*n*q) := by
    have one (v : V n) (hv : v ∈ S) : deg (G ⊓ outside T) v ≤ (1-20*a)*n*q := by
      refine (deg_of_adj (H := H) v ?_).trans (small v)
      intro w e
      obtain ⟨g,o⟩ := (inf_adj _ _ _ _).mp e
      by_contra z
      have tw := sub (mem_union_right _ (spread_mem.mpr
        ⟨v,hv,(sdiff_adj _ _ _ _).mpr ⟨g,z⟩⟩))
      have tv := sub (mem_union_left _ hv)
      exact ((fromRel_adj _ _ _).mp o).2.elim (fun a => a tw) (fun a => a tv)
    simpa only [total,sum_const,nsmul_eq_mul] using sum_le_sum one
  have le := le_of_not_gt (space S T hs hsr size)
  have sc : (0:ℝ) < S.card := by exact_mod_cast hs
  have hh : (T.card:ℝ) ≤ 4*a*n := by
    rw [size,Nat.cast_mul,Nat.cast_ofNat]
    linarith [show (S.card:ℝ) ≤ a*n from (Nat.cast_le.mpr hsr).trans hr]
  have m := mul_le_mul_of_nonneg_right hh (show 0 ≤ (S.card:ℝ)*q by positivity)
  have pos : 0 < a*(n:ℝ)*S.card*q := by
    have z : 0 < n := by omega
    positivity
  linarith only [le,upper,m,pos,mul_le_mul_of_nonneg_left lower hq.le]

lemma compl_deg (D : Graph n) (v : V n) :
    (n:ℝ) - 1 - (nbr D v).card ≤ deg Dᶜ v := by
  have h : n ≤ Dᶜ.degree v + D.degree v + 1 := by
    rw [degree_compl,Fintype.card_fin]
    omega
  rw [nbr_card]
  unfold deg
  have h' : (n:ℝ) ≤ (Dᶜ.degree v:ℝ) + D.degree v + 1 := by exact_mod_cast h
  rw [← Set.fintypeCard_eq_ncard,← Set.fintypeCard_eq_ncard,
    card_neighborSet_eq_degree,card_neighborSet_eq_degree]
  linarith

-- Choose S to be precisely the set of vertices violating accuracy.
-- Every edge of G outside D must have been deleted, so a large S would
-- witness a shortfall for the fixed test graph given by the complement of D.
lemma accurate_or_low (hp : 0 < p) (ha : 0 < a) (big : 1 ≤ a*n)
    (sub : G \ H ≤ D) (ok : ¬shortfall p (a^2/2) n Dᶜ (univ.filter fun v =>
      deg H v < ((n:ℝ) - (nbr D v).card - 10*a*n)*p) G) :
    ∃ X : Finset (V n), (X.card:ℝ) ≤ a*n/2 ∧ Accurate D H p a X := by
  let X := univ.filter fun v => deg H v < ((n:ℝ) - (nbr D v).card - 10*a*n)*p
  refine ⟨X,?_,fun x hx => le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  by_contra! many
  have low : ∀ v ∈ X, deg (G ⊓ Dᶜ) v ≤ p * deg Dᶜ v - 8*a*n*p := by
    intro v hv
    have le : deg (G ⊓ Dᶜ) v ≤ deg H v := by
      apply deg_of_adj
      intro w e
      obtain ⟨g,d⟩ := (inf_adj _ _ _ _).mp e
      by_contra z
      exact ((compl_adj _ _ _).mp d).2 (sub ((sdiff_adj _ _ _ _).mpr ⟨g,z⟩))
    have up := (mem_filter.mp hv).2
    linarith only [le,up,hp,mul_le_mul_of_nonneg_right (compl_deg D v) hp.le,
      mul_le_mul_of_nonneg_right big hp.le]
  have all := sum_le_sum low
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at all
  apply ok
  unfold shortfall total
  change _ < p * ∑ v ∈ X, deg Dᶜ v - _
  have z : 0 < a*n := by linarith
  have e := mul_lt_mul_of_pos_right many (show 0 < 8*a*n*p by
    rw [mul_assoc 8 a]; positivity)
  have nn : 0 ≤ a^2*n*n*p := by positivity
  linarith only [e,all,nn]

end Cuts


section SmallSets
variable {q a : ℝ}

lemma exp_power (hn : 0 < n) (k : ℕ) :
    (n:ℝ)^k = exp (k*log n) := by
  rw [Real.exp_nat_mul,exp_log (by exact_mod_cast hn : (0:ℝ) < n)]

lemma exp_cut {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (big : 7 * log n ≤ a^2 * n * q) :
    (n:ℝ)^(5*k) * exp (-(a^2*k*n*q)) ≤ 1/(n:ℝ)^2 := by
  have zn : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have zk : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity),exp_power hn (5*k),exp_power hn 2,← exp_add,← exp_add,
    exp_le_one_iff]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right big (by positivity : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_right zk hl]

def cuts (n k : ℕ) : Finset (Finset (V n) × Finset (V n)) :=
  univ.powersetCard k ×ˢ univ.powersetCard (4*k)

def missed (q a : ℝ) (k : ℕ) (G : Graph n) : Prop :=
  ∃ st ∈ cuts n k, shortfall q a k (outside st.2) st.1 G

lemma cuts_bound (n k : ℕ) : (cuts n k).card ≤ n^(5*k) := by
  rw [cuts,card_product,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)).trans_eq (by
    rw [← pow_add,show k+4*k=5*k by omega])

lemma missed_bound (hq : q ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) (big : 7 * log n ≤ a^2 * n * q) :
    mass q (missed (n:=n) q a k) ≤ 1/(n:ℝ)^2 := by
  refine (cover_mass hq _ (cuts n k)
    (fun st => shortfall q a k (outside st.2) st.1) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _st ∈ cuts n k, exp (-(a^2*k*n*q)) := by
      apply sum_le_sum
      intro st h
      have t := (mem_powersetCard.mp (mem_product.mp h).1).2
      exact low_free hq ha _ _ _ t.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine le_trans ?_ (exp_cut hn hk big)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cuts_bound n k) (exp_pos _).le

-- Union bound over both sides of every small cut, grouped by the size
-- of S. There are at most n^(5k) choices for S and its enlarged neighborhood.
lemma room_mass (hq : q ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n)
    (r : ℕ) (big : 7 * log n ≤ a^2 * n * q) :
    mass q (fun G : Graph n => ¬Room G q a r) ≤ 1/(n:ℝ) := by
  refine (cover_mass hq _ (Icc 1 n) (missed q a) ?_).trans ?_
  · intro G hG
    unfold Room at hG
    push Not at hG
    obtain ⟨S,T,pos,_,size,fail⟩ := hG
    exact ⟨S.card,mem_Icc.mpr ⟨pos,card_finset_fin_le S⟩,(S,T),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
        mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩,fail⟩
  calc
    _ ≤ ∑ _k ∈ Icc 1 n, 1/(n:ℝ)^2 :=
      sum_le_sum fun k hk => missed_bound hq ha hn k (mem_Icc.mp hk).1 big
    _ ≤ _ := by
      have h : (0:ℝ) < n := by exact_mod_cast hn
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show n+1-1=n by omega]
      field_simp
      exact le_rfl

end SmallSets


section LargeSets
variable {p a u δ d L : ℝ} {r m : ℕ}

-- For cores with at most L edges insert a factor exp(d*(L-|E(K)|)).
-- This makes the sum over all possible K a binomial generating function.
lemma scaled_cut (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u) (hd : 0 ≤ d)
    (L : ℝ) (K Q : Graph n) (S : Finset (V n)) :
    mass p (fun G => K ≤ G ∧ (K.edgeSet.ncard:ℝ) ≤ L ∧ shortfall p u n Q S G) ≤
      (p*exp (-d))^K.edgeSet.ncard * exp (d*L-u^2*n*n*p) := by
  have h0 := hp.1
  by_cases h : (K.edgeSet.ncard:ℝ) ≤ L
  · refine (mass_mono hp (fun G he => And.intro he.1 he.2.2)).trans ?_
    refine (low_probability hp hu K Q S n (card_finset_fin_le S)).trans ?_
    rw [mul_pow, mul_assoc (p ^ K.edgeSet.ncard),← exp_nat_mul,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h hd]
  · simp only [mass,sum_filter,h,false_and,and_false,if_false,sum_const_zero]
    positivity

lemma sum_scaled (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u) (hd : 0 ≤ d)
    (ht : exp (-d) ≤ u^2/2) (L : ℝ) (Q : Graph n → Graph n) (S : Finset (V n)) :
    mass p (fun G => ∃ K, K ≤ G ∧ (K.edgeSet.ncard:ℝ) ≤ L ∧ shortfall p u n (Q K) S G) ≤
      exp (d*L-u^2/2*n*n*p) := by
  have h0 := hp.1
  refine (cover_mass hp _ univ
    (fun K G => K ≤ G ∧ (K.edgeSet.ncard:ℝ) ≤ L ∧ shortfall p u n (Q K) S G)
    (by rintro G ⟨K,hK⟩; exact ⟨K,mem_univ _,hK⟩)).trans ?_
  calc
    _ ≤ ∑ K : Graph n, (p*exp (-d))^K.edgeSet.ncard * exp (d*L-u^2*n*n*p) :=
      sum_le_sum fun K _ => scaled_cut hp hu hd L K (Q K) S
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (gen_bound
        (by positivity : 0 ≤ p*exp (-d)) n) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ p*n*n)]

abbrev templates (n : ℕ) := (V n → V n) × Finset (V n)

lemma template_card (hn : 2 ≤ n) : Fintype.card (templates n) ≤ n^(2*n) := by
  rw [show 2*n=n+n by omega,pow_add]
  simp only [templates,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

-- The test graph may depend on the path code and K. Counting the path
-- codes and exceptional sets costs at most n^(2n) beyond the sum over K.
lemma uniform_tail (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u) (hd : 0 ≤ d)
    (ht : exp (-d) ≤ u^2/2) (hn : 2 ≤ n)
    (big : (d*L+4)*log n ≤ u^2/2*n*p)
    (Q : (V n → V n) → Graph n → Graph n) :
    mass p (fun G => ∃ (f : V n → V n) (S : Finset (V n)) (K : Graph n), K ≤ G ∧
      (K.edgeSet.ncard:ℝ) ≤ L*n*log n ∧ shortfall p u n (Q f K) S G) ≤ 1/(n:ℝ) := by
  let Y := L*n*log n
  have z : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 0 ≤ log n := log_nonneg h1
  refine (cover_mass hp _ (univ : Finset (templates n)) (fun t G => ∃ K, K ≤ G ∧
    (K.edgeSet.ncard:ℝ) ≤ Y ∧ shortfall p u n (Q t.1 K) t.2 G) ?_).trans ?_
  · rintro G ⟨f,S,K,hK⟩
    exact ⟨(f,S),mem_univ _,K,hK⟩
  calc
    _ ≤ ∑ _t : templates n, exp (d*Y-u^2/2*n*n*p) :=
      sum_le_sum fun t _ => sum_scaled hp hu hd ht Y (Q t.1) t.2
    _ ≤ (n:ℝ)^(2*n) * exp (d*Y-u^2/2*n*n*p) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast template_card hn) (exp_pos _).le
    _ ≤ _ := by
      rw [one_div,(show (n:ℝ)⁻¹ = exp (-log n) by rw [Real.exp_neg,exp_log z]),
        exp_power (n := n) (by omega) (2*n),← exp_add,exp_le_exp]
      unfold Y
      push_cast
      linarith only [mul_le_mul_of_nonneg_right big z.le,mul_le_mul_of_nonneg_right h1 hl,hl]

lemma predictable_tail (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 < a) (hd : 0 ≤ d)
    (ht : exp (-d) ≤ (a^2/2)^2/2) (hn : 2 ≤ n) (ga : 1 ≤ a*n)
    (big : (d*L+4)*log n ≤ (a^2/2)^2/2*n*p) (δ : ℝ) (r m : ℕ) :
    mass p (fun G : Graph n => ¬ Predictable G p a δ r m (L*n*log n)) ≤ 1/(n:ℝ) := by
  let Q := fun (f : V n → V n) (K : Graph n) =>
    (allowed (line (List.ofFn f)) K (start r) m δ)ᶜ
  have pos : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,hp1⟩
  refine le_trans ?_ (uniform_tail pos (by positivity : 0 < a^2/2) hd ht hn big Q)
  refine mass_mono pos ?_
  intro G bad
  by_contra fail
  apply bad
  intro K sub small f H h
  exact accurate_or_low hp ha ga h (fun t => fail ⟨f,_,K,sub,small,t⟩)

end LargeSets


section Sample
variable {p t q a ε C : ℝ} {r : ℕ} {G S H : Graph n}

def sampleEvent (H : Graph n) (a q t : ℝ) (K : Graph n) : Prop :=
  ∀ v, deg (H ⊓ K) v ≤ deg H v * t + a*n*q

def Sample (n : ℕ) (p a q : ℝ) :=
  ∀ H : Graph n, (∀ v, deg H v ≤ n*p) →
    1 - 1/(n:ℝ) ≤ mass (q/p) (sampleEvent H a q (q/p))

def Bounded (G : Graph n) (q : ℝ) := ∀ v, deg G v ≤ 2*n*q

def goodSample (q a : ℝ) (r : ℕ) (G : Graph n) := Room G q a r ∧ Bounded G q

def Usable (G : Graph n) (t q a : ℝ) (r : ℕ) :=
  mass t (fun K => ¬ goodSample q a r (G ⊓ K)) < 1/2

lemma bounded_mass (hq : q ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ 1) (sam : Sample n 1 a q) :
    mass q (fun G : Graph n => ¬Bounded G q) ≤ 1/(n:ℝ) := by
  have bound (v : V n) : deg (⊤ : Graph n) v ≤ n*1 := by
    rw [mul_one]
    unfold deg
    rw [← nbr_card]
    exact Nat.cast_le.mpr (card_finset_fin_le _)
  have s := sam ⊤ bound
  rw [div_one] at s
  have h : 1 - 1/(n:ℝ) ≤ mass q (fun G : Graph n => Bounded G q) := by
    refine s.trans (mass_mono hq ?_)
    intro G ev v
    have w := ev v
    rw [top_inf_eq] at w
    linarith only [w,mul_le_mul_of_nonneg_right (bound v) hq.1,
      mul_le_mul_of_nonneg_right ha (mul_nonneg (by positivity : (0:ℝ) ≤ n) hq.1)]
  linarith only [h,mass_compl q (fun G : Graph n => Bounded G q)]

lemma edge_count (h : Bounded G q) : (G.edgeSet.ncard:ℝ) ≤ (n:ℝ)*n*q := by
  have z : ∑ v, (G.degree v:ℝ) ≤ ∑ _v : V n, 2*(n:ℝ)*q := by
    apply sum_le_sum
    intro v _
    have hv := h v
    unfold deg at hv
    rwa [← Set.fintypeCard_eq_ncard,card_neighborSet_eq_degree] at hv
  rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,edgeFinset_card,
    Set.fintypeCard_eq_ncard,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  push_cast at z
  linarith

lemma bad_sample_mass (hq : q ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hn : 1 ≤ n) (r : ℕ) (big : 7 * log n ≤ a^2 * n * q) (sam : Sample n 1 a q) :
    mass q (fun G : Graph n => ¬goodSample q a r G) ≤ 2 * (1/(n:ℝ)) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (room_mass hq ha hn r big) (bounded_mass hq ha1 sam))
  refine le_trans ?_ (mass_or hq _ _)
  exact mass_mono hq fun G h => not_and_or.mp h

lemma usable_mass (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (pt : p*t = q) (small : mass q (fun G : Graph n => ¬goodSample q a r G) ≤ 2 * (1/(n:ℝ))) :
    mass p (fun G : Graph n => ¬ Usable G t q a r) ≤ 4 * (1/(n:ℝ)) := by
  let bad := fun G : Graph n => ¬goodSample q a r G
  let A := @Finset.filter (Graph n) (fun G => ¬ Usable G t q a r)
    (fun _ => Classical.propDecidable _) univ
  have b : mass p (fun G : Graph n => ¬ Usable G t q a r) * (1/2) ≤ mass q bad := by
    have thin := mass_thin p t bad
    rw [pt] at thin
    rw [← thin]
    change (∑ G ∈ A, weight p G) * _ ≤ _
    rw [sum_mul]
    refine le_trans (b := ∑ G ∈ A, weight p G * mass t (fun K => bad (G ⊓ K))) ?_ ?_
    · exact sum_le_sum fun G hG =>
        mul_le_mul_of_nonneg_left (le_of_not_gt (filter_test.mp hG).2) (wpos hp G)
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun G _ _ => mul_nonneg (wpos hp G) (mass_pos ht _))
  linarith only [b,small]

-- For a usable G and each fixed H the two requirements on the random
-- sample have probabilities adding to more than one. The resulting sample
-- is allowed to depend on H.
lemma obtain_sample (s : Sample n p a q) (ht : q/p ∈ Set.Icc (0:ℝ) 1) (hn : 2 ≤ n)
    (h : Usable G (q/p) q a r) (bc : ∀ v, deg H v ≤ n*p) :
    ∃ K : Graph n, goodSample q a r (G ⊓ K) ∧ sampleEvent H a q (q/p) K := by
  by_contra! fail
  have b := (s H bc).trans <|
    mass_mono ht (B := fun K => ¬goodSample q a r (G ⊓ K))
      (fun K he hk => fail K hk he)
  have num : (2:ℝ) ≤ n := by exact_mod_cast hn
  have little : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) num
  unfold Usable at h
  linarith only [b,h,little]

lemma survives (hp : 0 < p) (hq : 0 < q) (ht : q/p ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < a) (big : 1 < ε*n) (hs : 1000*a ≤ ε)
    (hn : 3 ≤ n) (h4 : 4*r ≤ n) (rr : (r:ℝ) ≤ a*n) (sam : Sample n p a q)
    (good : Usable G (q/p) q a r) {σ : Equiv.Perm (V n)} (o : Ordered H p ε σ) :
    ∃ F : Graph n, F ≤ G \ H ∧ Expands F r ∧ (F.edgeSet.ncard:ℝ) ≤ (n:ℝ)*n*q := by
  have bc : ∀ v, deg H v ≤ n*p := fun v =>
    (cap hn hp big o v).trans (sub_le_self _ (mul_nonneg (by linarith) hp.le))
  obtain ⟨K,⟨room,small⟩,ok⟩ := obtain_sample sam ht (by omega) good bc
  refine ⟨(G ⊓ K) \ (H ⊓ K),?_,?_,?_⟩
  · intro u v e
    rw [sdiff_adj,inf_adj,inf_adj] at e
    exact (sdiff_adj _ _ _ _).mpr ⟨e.1.1,fun f => e.2 ⟨f,e.1.2⟩⟩
  · refine room_expands room hq ha rr h4 ?_
    intro v
    have h := (ok v).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (cap hn hp big o v) ht.1) _)
    have f : ((n:ℝ)*p - ε*n*p)*(q/p) = (n:ℝ)*q - ε*n*q := by field_simp
    rw [f] at h
    linarith only [h,mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)*q by positivity),
      show 0 ≤ a*n*q by positivity]
  · exact (Nat.cast_le.mpr (Set.ncard_le_ncard (edgeSet_mono sdiff_le))).trans (edge_count small)

end Sample


def Good (G : Graph n) (p ε : ℝ) :=
  ∀ H : Graph n, H ≤ G →
    (∃ order : Equiv.Perm (Fin n),
      (∀ i j, i ≤ j → (H.neighborSet (order j)).ncard ≤ (H.neighborSet (order i)).ncard) ∧
      ∀ i : Fin n, 2 * (i.val + 1) < n →
        let rank : ℝ := (i.val + 1 : ℕ)
        ((H.neighborSet (order i)).ncard : ℝ) ≤ ((n:ℝ) - rank)*p - ε*n*p ∨
        ∃ j : Fin n, (j.val+1 : ℤ) = ⌊(n:ℝ)-rank-ε*n⌋ ∧
          ((H.neighborSet (order j)).ncard:ℝ) ≤ rank*p-ε*n*p) → (G \ H).IsHamiltonian

section Finish
variable {p ε C₀ d a δ : ℝ} {j m : ℕ}

lemma fee_pos (m : ℕ) : 0 < fee m := by unfold fee; positivity

-- The two bad events have mass at most 1/n and 4/n. On their common
-- complement every admissible deletion leaves a sparse expander, and the
-- degree estimate applies to the core constructed from that expander.
set_option maxHeartbeats 1600000 in
lemma finite_estimate (ha : 0 < a) (ha1 : a ≤ 1/1000) (eps : 1000*a ≤ ε)
    (hd : 0 ≤ d) (ht : exp (-d) ≤ (a^2/2)^2/2)
    (hδ : 0 < δ) (gap : amp a (3^j) * δ < a^2/4) (mc : 4*3^j ≤ m)
    (rounds : 2 ≤ (j:ℝ)*a)
    (hn : 3 ≤ n) (hlog : 1 ≤ log n) (size : (m:ℝ)+10 ≤ a*n)
    (hp : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C₀) (h0 : 7 ≤ a^2*C₀)
    (big : (d*(C₀ + fee m/δ)+4)*log n ≤ (a^2/2)^2/2*n*p)
    (hqp : C₀ * log n / n ≤ p)
    (sam : Sample n p a (C₀*log n/n)) (sam1 : Sample n 1 a (C₀*log n/n)) :
    mass p (fun G : Graph n => ¬Good G p ε) ≤ 5 * (1/(n:ℝ)) := by
  let q := C₀*log n/n
  let r := ⌊a*n⌋₊
  let L := C₀ + fee m/δ
  have z : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l0 : 0 < log n := by linarith
  have hq : 0 < q := by unfold q; positivity
  have rr : (r:ℝ) ≤ a*n := Nat.floor_le (by positivity)
  have rr' : a*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have h4 : 4*r ≤ n := by
    have t : 4*(r:ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right ha1 z.le]
    exact_mod_cast t
  have ga : 1 ≤ a*n := by linarith [show (0:ℝ) ≤ m by positivity]
  have he : 1 < ε*n := by linarith [mul_le_mul_of_nonneg_right eps z.le]
  have ne : (n:ℝ)*q = C₀*log n := mul_div_cancel₀ _ z.ne'
  have qhigh : 7*log n ≤ a^2*n*q := by
    rw [mul_assoc (a^2) (n:ℝ),ne,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h0 l0.le
  have hu : q/p ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hqp⟩
  have pp : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,hp1⟩
  have qq : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.le,hqp.trans hp1⟩
  have first := predictable_tail hp hp1 ha hd ht (by omega : 2 ≤ n) ga big δ r m
  have samples := bad_sample_mass qq ha (by linarith) (by omega : 1 ≤ n) r qhigh sam1
  have second := usable_mass pp hu (mul_div_cancel₀ q hp.ne') samples
  have combined := (mass_or pp
    (fun G : Graph n => ¬ Predictable G p a δ r m (L*n*log n))
    (fun G : Graph n => ¬ Usable G (q/p) q a r)).trans (add_le_add first second)
  refine le_trans (mass_mono pp ?_) (combined.trans (by linarith))
  intro G fail
  by_contra! g
  apply fail
  rintro H _ ⟨σ,s,o⟩
  have ord : Ordered H p ε σ :=
    ⟨fun i j e => Nat.cast_le.mpr (s i j e),o⟩
  obtain ⟨F,f,ex,c⟩ := survives hp hq hu ha he eps hn h4 rr sam g.2 ord
  refine deterministic hn ha hδ hp gap rr rr' size mc rounds eps g.1 ord f ex ?_
  have fs := mul_le_mul_of_nonneg_left hlog
    (by have := fee_pos m; positivity : 0 ≤ fee m / δ * n)
  rw [mul_assoc (n:ℝ) (n:ℝ) q,ne] at c
  unfold L
  linarith only [fs,c]

lemma tail_constants (a : ℝ) (ha : 0 < a) :
    ∃ d : ℝ, 0 ≤ d ∧ exp (-d) ≤ (a^2/2)^2/2 := by
  let v := (a^2/2)^2/2
  have hv : 0 < v := by unfold v; positivity
  refine ⟨v⁻¹,by positivity,?_⟩
  rw [exp_neg]
  exact (inv_anti₀ (by positivity : 0 < v⁻¹) (by linarith [add_one_le_exp (v⁻¹)] )).trans_eq
    (inv_inv v)

lemma eventually_size (ha : 0 < a) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (m:ℝ)+10 ≤ a*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((m:ℝ)+10)/a))]
    with n h
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp h

lemma log_large (hn : 3 ≤ n) : 1 ≤ log n := by
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_log_iff_exp_le (by linarith : (0:ℝ) < n)]
  linarith [Real.exp_one_lt_d9]

set_option maxHeartbeats 1600000 in
lemma conclusion (ε : ℝ) (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ᶠ n : ℕ in atTop, C * log (n:ℝ) / (n:ℝ) ≤ p n) →
        Tendsto (fun n => mass (p n) (fun G : Graph n => Good G (p n) ε)) atTop (𝓝 1) := by
  let a := min (ε/1000) (1/1000)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1/1000 := min_le_right _ _
  have eps : 1000*a ≤ ε := by linarith [show a ≤ ε/1000 from min_le_left _ _]
  obtain ⟨j,round⟩ := exists_nat_ge (2/a)
  have rounds : 2 ≤ (j:ℝ)*a := (div_le_iff₀ ha).mp round
  let m := 4*3^j
  let δ := (a^2/8) / amp a (3^j)
  have ap : 0 < amp a (3^j) := one_pos.trans_le (amp_ge ha _)
  have hδ : 0 < δ := by unfold δ; positivity
  have gap : amp a (3^j) * δ < a^2/4 := by
    unfold δ
    rw [mul_div_cancel₀ _ ap.ne']
    linarith [sq_pos_of_pos ha]
  obtain ⟨d,hd,ht⟩ := tail_constants a ha
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/arxiv-1810.12433.R1.H2.lean (via LTS Wiki)
  obtain ⟨M,hM,choice⟩ := CoinGraph.sample a ha
  let C₀ := max M (7/a^2)
  have hc : 0 < C₀ := hM.trans_le (le_max_left _ _)
  have h0 : 7 ≤ a^2*C₀ := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  let v := (a^2/2)^2/2
  let d' := d*(C₀+fee m/δ)+4
  let C := max C₀ (d'/v)
  have lc : C₀ ≤ C := le_max_left _ _
  have bigC : d' ≤ C*v := (div_le_iff₀ (by unfold v; positivity)).mp (le_max_right _ _)
  refine ⟨C,hc.trans_le lc,?_⟩
  intro p hp eventual
  have bad : ∀ᶠ n : ℕ in atTop, mass (p n) (fun G : Graph n => ¬Good G (p n) ε) ≤
      5 * (1/(n:ℝ)) := by
    filter_upwards [eventually_ge_atTop 3,eventual,eventually_size ha m,
      choice C₀ (le_max_left _ _)] with n hn lo hlarge hsam
    have hl := log_large hn
    have z : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have lp : 0 < log n := by linarith
    have hqp : C₀ * log n / n ≤ p n :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lc lp.le) z.le).trans lo
    have hp0 : 0 < p n := lt_of_lt_of_le (by positivity) hqp
    have big : d'*log n ≤ v*n*p n := by
      have w := mul_le_mul_of_nonneg_left ((div_le_iff₀ z).mp lo) (by unfold v; positivity : 0 ≤ v)
      linarith only [w,mul_le_mul_of_nonneg_right bigC lp.le]
    have sample (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (hqx : C₀*log n/n ≤ x) :
        Sample n x a (C₀*log n/n) := by
      intro H cap
      refine (hsam x hx hx1 hqx H cap).trans_eq ?_
      unfold mass
      apply sum_congr _ (fun _ _ => rfl)
      ext K
      simp only [mem_filter,sampleEvent,deg]
    refine finite_estimate ha ha1 eps hd ht hδ gap (le_refl m) rounds hn hl hlarge
      hp0 (hp n).2 hc h0 big hqp ?_ ?_
    · exact sample (p n) hp0 (hp n).2 hqp
    · exact sample 1 one_pos le_rfl (hqp.trans (hp n).2)
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have bot : Tendsto (fun n : ℕ => 1 - 5 * (1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (inv.const_mul 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot tendsto_const_nhds ?_ ?_
  · filter_upwards [bad] with n h
    linarith only [h,mass_compl (p n) (fun G : Graph n => Good G (p n) ε)]
  · filter_upwards with n
    have pos : p n ∈ Set.Icc (0:ℝ) 1 := hp n
    linarith only [mass_compl (p n) (fun G : Graph n => Good G (p n) ε),
      mass_pos pos (fun G : Graph n => ¬Good G (p n) ε)]
end Finish
end Shifted
end

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12433.main := by
  exact fun ε hε => Shifted.conclusion ε hε

