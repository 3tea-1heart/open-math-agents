import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2

-- Reduction Erdos64.erdos_64.R3.H2.R2.H2.R3 of step Erdos64.erdos_64.R3.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R3

open SimpleGraph Finset

/-
For D = the sum of the positive deficits below degree three, run
induction on the order with budget D ≤ 2. Deleting a minimum-degree
vertex leaves D ≤ 3, since at minimum degree three we start at D = 0.
A minimal obstruction would therefore leave a graph of minimum
degree two with exactly three vertices of degree two (terminals).

Every nonempty subgraph of that residue has D ≥ 3. In any such
subgraph with D = 3, each terminal reaches each other vertex by
a simple path of length 2^j - 1. To see this, add the missing
edge. This drops the deficit to at most two, so induction gives
a power-of-two cycle. It has to use the new edge.

The two remaining questions concern this class of graphs. H1 asks
whether the sets reached from two terminals meet at a common index.
H2 concerns just the first such index. For some endpoint the sum
of the products of the two vertex loads off the endpoint should be
less than the product of the two family sizes. Both families are
the full sets of simple paths of that length. The union bound then
gives two paths meeting only at the endpoint. Adding the two edges
from the removed vertex completes the cycle.

Related background on minimal counterexamples and the variant with
one deficient vertex is in Ducoffe and Dumitru, arXiv 2609.28594,
Sections 2 and 4.1.
-/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, 2 ≤ G.degree x) → (∑ x : V, (3 - G.degree x)) = 3 →
    (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ (W : Type) [Fintype W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
        (f : F →g G), Function.Injective f →
        3 ≤ (∑ z : W, (3 - F.degree z)) ∧
        ((∑ z : W, (3 - F.degree z)) = 3 →
          ∀ t, F.degree t = 2 → ∀ y, t ≠ y →
            ∃ (j : ℕ) (p : F.Walk t y), 1 ≤ j ∧ p.IsPath ∧ p.length + 1 = 2 ^ j)) →
    ∀ a b, a ≠ b → G.degree a = 2 → G.degree b = 2 →
    (∀ c, G.Adj a c → ¬ G.Adj b c) →
    ∃ i : ℕ, 1 ≤ i ∧ ∃ (w : V) (p : G.Walk a w) (q : G.Walk b w),
      p.IsPath ∧ q.IsPath ∧ p.length + 1 = 2 ^ i ∧ q.length + 1 = 2 ^ i

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, 2 ≤ G.degree x) → (∑ x : V, (3 - G.degree x)) = 3 →
    (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ (W : Type) [Fintype W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
        (f : F →g G), Function.Injective f →
        3 ≤ (∑ z : W, (3 - F.degree z)) ∧
        ((∑ z : W, (3 - F.degree z)) = 3 →
          ∀ t, F.degree t = 2 → ∀ y, t ≠ y →
            ∃ (j : ℕ) (p : F.Walk t y), 1 ≤ j ∧ p.IsPath ∧ p.length + 1 = 2 ^ j)) →
    ∀ a b, a ≠ b → G.degree a = 2 → G.degree b = 2 →
    (∀ c, G.Adj a c → ¬ G.Adj b c) →
    ∀ i : ℕ, 1 ≤ i →
    (∃ (w : V) (p : G.Walk a w) (q : G.Walk b w),
      p.IsPath ∧ q.IsPath ∧ p.length + 1 = 2 ^ i ∧ q.length + 1 = 2 ^ i) →
    (∀ j : ℕ, 1 ≤ j → j < i → ¬ ∃ (w : V) (p : G.Walk a w) (q : G.Walk b w),
      p.IsPath ∧ q.IsPath ∧ p.length + 1 = 2 ^ j ∧ q.length + 1 = 2 ^ j) →
    ∃ (w : V) (P : Finset (G.Walk a w)) (Q : Finset (G.Walk b w)),
      (∀ p, p ∈ P ↔ p.IsPath ∧ p.length + 1 = 2 ^ i) ∧
      (∀ q, q ∈ Q ↔ q.IsPath ∧ q.length + 1 = 2 ^ i) ∧
      (∑ t : V, (P.filter (fun p => t ≠ w ∧ t ∈ p.support)).card *
          (Q.filter (fun q => t ≠ w ∧ t ∈ q.support)).card) < P.card * Q.card

lemma meet {V : Type} {G : SimpleGraph V} {u v : V}
    (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (apart : ∀ x, x ∈ p.support → x ∈ q.support → x = u ∨ x = v)
    (i : ℕ) (hi : 1 ≤ i) (lp : p.length = 2^i) (lq : q.length = 2^i) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have ex {a b : V} (s : G.Walk a b) (hs : s.IsPath) : a ∉ s.support.tail := by
    have h := hs.support_nodup
    rw [← s.cons_tail_support,List.nodup_cons] at h
    exact h.1
  have d : p.support.tail.Disjoint q.reverse.support.tail := by
    intro x hx hy
    have hx' := List.mem_of_mem_tail hx
    have hy' := List.mem_of_mem_tail hy
    rw [Walk.support_reverse,List.mem_reverse] at hy'
    exact (apart x hx' hy').elim (fun e => ex p hp (e ▸ hx))
      (fun e => ex q.reverse hq.reverse (e ▸ hy))
  have big : 1 < p.length := by
    rw [lp]
    exact one_lt_pow₀ (by decide) (by omega)
  refine ⟨i+1,u,p.append q.reverse,by omega,hp.isCycle_append hq.reverse d (Or.inl big),?_⟩
  rw [Walk.length_append,Walk.length_reverse,lp,lq,pow_succ]
  omega

lemma square {V : Type} {G : SimpleGraph V} {u v a b : V}
    (uv : u ≠ v) (ab : a ≠ b)
    (ua : G.Adj u a) (av : G.Adj a v) (ub : G.Adj u b) (bv : G.Adj b v) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  apply meet (Walk.cons ua (Walk.cons av Walk.nil)) (Walk.cons ub (Walk.cons bv Walk.nil))
    _ _ _ 1 (by decide) rfl rfl
  · simp [Walk.isPath_def,ua.ne,av.ne,uv]
  · simp [Walk.isPath_def,ub.ne,bv.ne,uv]
  · intro x hx hy
    simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    grind

lemma liftArms {V : Type} {G : SimpleGraph V} (r : V) {x y w : {z : V // z ≠ r}}
    (rx : G.Adj r x.val) (ry : G.Adj r y.val) (i : ℕ) (hi : 1 ≤ i)
    (p : (G.induce {z | z ≠ r}).Walk x w) (q : (G.induce {z | z ≠ r}).Walk y w)
    (hp : p.IsPath) (hq : q.IsPath)
    (lp : p.length + 1 = 2^i) (lq : q.length + 1 = 2^i)
    (apart : ∀ t, t ∈ p.support → t ∈ q.support → t = w) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  let f : G.induce {z | z ≠ r} ↪g G := Embedding.induce _
  have avoid {a b : {z : V // z ≠ r}} (s : (G.induce {z | z ≠ r}).Walk a b) :
      r ∉ (s.map f.toHom).support := by
    rw [Walk.support_map]
    intro hit
    obtain ⟨u,_,e⟩ := List.mem_map.mp hit
    exact u.property e
  change G.Adj r (f.toHom x) at rx
  change G.Adj r (f.toHom y) at ry
  apply meet (Walk.cons rx (p.map f.toHom)) (Walk.cons ry (q.map f.toHom))
    ((hp.map f.injective).cons (avoid p)) ((hq.map f.injective).cons (avoid q))
    _ i hi (by simpa only [Walk.length_cons,Walk.length_map] using lp) (by simpa only [Walk.length_cons,Walk.length_map] using lq)
  intro t h1 h2
  by_cases e : t = r
  · exact .inl e
  simp only [Walk.support_cons,Walk.support_map,List.mem_cons,List.mem_map,e,false_or] at h1 h2
  obtain ⟨u,hu,ut⟩ := h1
  obtain ⟨v,hv,vt⟩ := h2
  have uv : u = v := f.injective (ut.trans vt.symm)
  subst v
  exact .inr (ut.symm.trans (congrArg (fun a => f a) (apart u hu hv)))

lemma leadingEdge {V : Type} {G : SimpleGraph V} (e : Sym2 V) (l : List (Sym2 V))
    {v : V} (c : G.Walk v v) (tail : List (Sym2 V))
    (hc : c.IsCycle) (he : c.edges = l ++ e :: tail) :
    ∃ (x y : V) (h : G.Adj x y) (q : G.Walk y x),
      e = s(x,y) ∧ (Walk.cons h q).IsCycle ∧ q.length + 1 = c.length := by
  induction l generalizing v tail with
  | nil =>
    cases c with
    | nil => simp at he
    | cons h q =>
      rw [Walk.edges_cons,List.nil_append,List.cons.injEq] at he
      exact ⟨_,_,h,q,he.1.symm,hc,rfl⟩
  | cons a l ih =>
    cases c with
    | nil => simp at he
    | cons h q =>
      rw [Walk.edges_cons,List.cons_append,List.cons.injEq] at he
      have hc' : (q.concat h).IsCycle := by
        have rev : (Walk.cons h.symm q.reverse).IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length] at hc ⊢
          simpa using And.intro hc.1.reverse hc.2
        simpa [Walk.concat_eq_append] using rev.reverse
      have ord : (q.concat h).edges = l ++ e :: (tail ++ [a]) := by
        rw [Walk.edges_concat,List.concat_eq_append,he.1,he.2,List.append_assoc]
        rfl
      obtain ⟨x,y,f,p,heq,cyc,len⟩ := ih _ _ hc' ord
      exact ⟨x,y,f,p,heq,cyc,by simpa using len⟩

lemma cutNewEdge {V : Type} (G : SimpleGraph V) (a b : V)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {v : V} (c : (G ⊔ edge a b).Walk v v) (hc : c.IsCycle) (k : ℕ)
    (hk : 2 ≤ k) (hlen : c.length = 2 ^ k) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2 ^ k := by
  have present : s(a,b) ∈ c.edges := by
    by_contra absent
    have real : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have mem := c.edges_subset_edgeSet he
      rw [edgeSet_sup,edgeSet_edge] at mem
      exact mem.elim id (fun h => False.elim (absent ((Set.mem_singleton_iff.mp h.1) ▸ he)))
    exact bad ⟨k,v,c.transfer G real,hk,hc.transfer real,(c.length_transfer real).trans hlen⟩
  obtain ⟨l,t,split⟩ := List.append_of_mem present
  obtain ⟨x,y,h,p,he,hcyc,hp⟩ := leadingEdge _ l c t hc split
  have path : p.IsPath := by simpa using hcyc.isPath_tail
  have uniq : s(x,y) ∉ p.edges := by
    have trail := (Walk.isCycle_def _ |>.mp hcyc).1.edges_nodup
    rw [Walk.edges_cons,List.nodup_cons] at trail
    exact trail.1
  have real : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e hm
    have mem := p.edges_subset_edgeSet hm
    rw [edgeSet_sup,edgeSet_edge] at mem
    exact mem.elim id (fun h' =>
      False.elim (uniq (((Set.mem_singleton_iff.mp h'.1).trans he) ▸ hm)))
  have pr : (p.transfer G real).IsPath := path.transfer real
  have len : (p.transfer G real).length + 1 = 2 ^ k := by rw [Walk.length_transfer,hp,hlen]
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,pr.reverse,by simpa using len⟩
  · exact ⟨_,pr,len⟩

lemma saturation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : (∑ x : V, (3 - G.degree x)) = 3)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (smaller : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∑ x : V, (3 - H.degree x)) ≤ 2 →
      ∃ (k : ℕ) (v : V) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ a, G.degree a = 2 → ∀ b, a ≠ b →
      ∃ (i : ℕ) (p : G.Walk a b), 1 ≤ i ∧ p.IsPath ∧ p.length + 1 = 2 ^ i := by
  intro a da b ne
  by_cases ha : G.Adj a b
  · exact ⟨1,Walk.cons ha Walk.nil,by decide,by simp [Walk.isPath_def,ne],rfl⟩
  let H := G ⊔ edge a b
  have sub : G ≤ H := le_sup_left
  have step : G.degree a < H.degree a := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    refine card_lt_card ⟨fun x hx => (H.mem_neighborFinset a x).mpr
      (sub ((G.mem_neighborFinset a x).mp hx)),?_⟩
    intro rev
    apply ha
    exact (G.mem_neighborFinset a b).mp (rev ((H.mem_neighborFinset a b).mpr
      ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)))))
  have lt : (∑ x : V, (3 - H.degree x)) < ∑ x : V, (3 - G.degree x) := by
    apply sum_lt_sum
    · exact fun x _ => Nat.sub_le_sub_left (degree_le_of_le sub) _
    · exact ⟨a,mem_univ _,by omega⟩
  obtain ⟨k,v,c,hk,hc,len⟩ := smaller H (by omega)
  obtain ⟨q,path,lq⟩ := cutNewEdge G a b bad c hc k hk len
  exact ⟨k,q,by omega,path,lq⟩

lemma hereditary {n : ℕ} (smaller : ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < n →
      ∀ (F : SimpleGraph W) [DecidableRel F.Adj], (∑ z : W, (3 - F.degree z)) ≤ 2 →
        ∃ (k : ℕ) (v : W) (c : F.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] (size : Fintype.card V < n)
    (G : SimpleGraph V) (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ (W : Type) [Fintype W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
        (f : F →g G), Function.Injective f →
        3 ≤ (∑ z : W, (3 - F.degree z)) ∧
        ((∑ z : W, (3 - F.degree z)) = 3 →
          ∀ t, F.degree t = 2 → ∀ y, t ≠ y →
            ∃ (j : ℕ) (p : F.Walk t y), 1 ≤ j ∧ p.IsPath ∧ p.length + 1 = 2 ^ j) := by
  classical
  intro W fw nw F df f inj
  have lt : Fintype.card W < n := (Fintype.card_le_of_injective f inj).trans_lt size
  have badF : ¬ ∃ (k : ℕ) (v : W) (c : F.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    rintro ⟨k,v,c,hk,hc,len⟩
    exact bad ⟨k,_,c.map f,hk,hc.map inj,by simpa using len⟩
  constructor
  · by_contra! few
    exact badF (smaller W lt F (by omega))
  · intro eq
    exact saturation F eq badF (smaller W lt)

lemma sumAtRoot {V : Type} [Fintype V] [DecidableEq V] (f : V → ℕ) (r : V) :
    f r + (∑ x : {z : V // z ≠ r}, f x.val) = ∑ x, f x := by
  let eqType : Fintype {x : V // x = r} := Subtype.fintype _
  let sing : Unique {x : V // x = r} :=
    ⟨⟨⟨r,rfl⟩⟩, fun x => Subtype.ext x.property⟩
  have split := Fintype.sum_subtype_add_sum_subtype (fun x => x = r) f
  rw [Fintype.sum_unique] at split
  exact split

lemma degreeAfter {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (x : {z : V // z ≠ r}) :
    G.degree x.val =
    (G.induce {z | z ≠ r}).degree x + (if G.Adj r x.val then 1 else 0) := by
  have c : (G.induce {z | z ≠ r}).degree x =
      ((G.neighborFinset x.val).erase r).card := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro y hy
      exact mem_erase.mpr ⟨y.property,(G.mem_neighborFinset _ _).mpr (((G.induce {z | z ≠ r}).mem_neighborFinset x y).mp hy)⟩
    · intro a _ b _ he
      exact Subtype.ext he
    · intro y hy
      obtain ⟨ne,hy'⟩ := mem_erase.mp hy
      exact ⟨⟨y,ne⟩,(mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset _ _).mp hy'),rfl⟩
  rw [c,← card_neighborFinset_eq_degree]
  by_cases ha : G.Adj r x.val
  · rw [if_pos ha,card_erase_add_one ((G.mem_neighborFinset _ _).mpr ha.symm)]
  · rw [if_neg ha,erase_eq_of_notMem (fun h => ha ((G.mem_neighborFinset _ _).mp h).symm),add_zero]

lemma degreeSum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) :
    (∑ x : {z : V // z ≠ r}, if G.Adj r x.val then 1 else 0) = G.degree r := by
  have eq := sumAtRoot (fun x => if G.Adj r x then 1 else 0) r
  rw [if_neg (G.loopless.irrefl r),zero_add] at eq
  rw [eq,sum_boole,Nat.cast_id,← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

lemma removal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) :
    (∑ x : {z : V // z ≠ r}, (3 - (G.induce {z | z ≠ r}).degree x)) + (3 - G.degree r) ≤
      (∑ x : V, (3 - G.degree x)) + G.degree r := by
  have ub : (∑ x : {z : V // z ≠ r}, (3 - (G.induce {z | z ≠ r}).degree x)) ≤
      ∑ x : {z : V // z ≠ r}, (3 - G.degree x.val + if G.Adj r x.val then 1 else 0) := by
    refine sum_le_sum fun x _ => ?_
    rw [degreeAfter G r x]
    omega
  rw [sum_add_distrib,degreeSum] at ub
  have tot := sumAtRoot (fun z => 3 - G.degree z) r
  omega

lemma tightDeletion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (minr : ∀ x, G.degree r ≤ G.degree x)
    (small : (∑ x : V, (3 - G.degree x)) ≤ 2)
    (large : 3 ≤ ∑ x : {z : V // z ≠ r}, (3 - (G.induce {z | z ≠ r}).degree x)) :
    2 ≤ G.degree r ∧ (∑ x : {z : V // z ≠ r}, (3 - (G.induce {z | z ≠ r}).degree x)) = 3 ∧
    ∀ x : {z : V // z ≠ r}, G.Adj r x.val → (G.induce {z | z ≠ r}).degree x ≤ 2 := by
  have dr : G.degree r ≤ 3 := by
    by_contra! high
    have zero : (∑ x : {z : V // z ≠ r}, (3 - (G.induce {z | z ≠ r}).degree x)) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have a := minr x.val
      rw [degreeAfter G r x] at a
      split at a <;> omega
    omega
  have bound : (∑ x : V, (3 - G.degree x)) + G.degree r ≤ 3 + (3 - G.degree r) := by
    by_cases h : G.degree r = 3
    · have z : (∑ x : V, (3 - G.degree x)) = 0 :=
        sum_eq_zero fun x _ => Nat.sub_eq_zero_of_le (h ▸ minr x)
      omega
    · omega
  have remove := removal G r
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  by_contra! tooBig
  have strict : (∑ x : {z : V // z ≠ r}, (3 - (G.induce {z | z ≠ r}).degree x)) <
      ∑ x : {z : V // z ≠ r}, (3 - G.degree x.val + if G.Adj r x.val then 1 else 0) := by
    apply sum_lt_sum
    · intro y _
      rw [degreeAfter G r y]
      omega
    · exact ⟨x,mem_univ _,by rw [if_pos hx]; omega⟩
  rw [sum_add_distrib,degreeSum] at strict
  have tot := sumAtRoot (fun z => 3 - G.degree z) r
  omega

lemma noInduced {V : Type} {G : SimpleGraph V} (r : V)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ¬ ∃ (k : ℕ) (v : {z : V // z ≠ r}) (c : (G.induce {z | z ≠ r}).Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  rintro ⟨k,v,c,hk,hc,len⟩
  let f : G.induce {z | z ≠ r} ↪g G := Embedding.induce _
  exact bad ⟨k,_,c.map f.toHom,hk,hc.map f.injective,by simpa using len⟩

lemma noLeaf {n : ℕ} (smaller : ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < n →
      ∀ (F : SimpleGraph W) [DecidableRel F.Adj], (∑ z : W, (3 - F.degree z)) ≤ 2 →
        ∃ (k : ℕ) (v : W) (c : F.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [Nontrivial V] (size : Fintype.card V ≤ n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : (∑ x : V, (3 - G.degree x)) = 3)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∀ x, 2 ≤ G.degree x := by
  classical
  intro x
  by_contra! h
  have r := removal G x
  have lt : Fintype.card {z : V // z ≠ x} < Fintype.card V :=
    Fintype.card_subtype_lt (x := x) (fun f => f rfl)
  obtain ⟨y,ne⟩ := exists_ne x
  let inhabit : Nonempty {z : V // z ≠ x} := ⟨⟨y,ne⟩⟩
  apply noInduced x bad
  exact smaller _ (lt.trans_le size) (G.induce {z | z ≠ x}) (by omega)

lemma solveSmallDeficit (arms :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ x, 2 ≤ G.degree x) → (∑ x : V, (3 - G.degree x)) = 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type) [Fintype W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
          (f : F →g G), Function.Injective f →
          3 ≤ (∑ z : W, (3 - F.degree z)) ∧
          ((∑ z : W, (3 - F.degree z)) = 3 →
            ∀ t, F.degree t = 2 → ∀ y, t ≠ y →
              ∃ (j : ℕ) (p : F.Walk t y), 1 ≤ j ∧ p.IsPath ∧ p.length + 1 = 2 ^ j)) →
      ∀ a b, a ≠ b → G.degree a = 2 → G.degree b = 2 →
      (∀ c, G.Adj a c → ¬ G.Adj b c) →
        ∃ (i : ℕ) (w : V) (p : G.Walk a w) (q : G.Walk b w),
        1 ≤ i ∧ p.IsPath ∧ q.IsPath ∧ p.length + 1 = 2 ^ i ∧ q.length + 1 = 2 ^ i ∧
        ∀ t, t ∈ p.support → t ∈ q.support → t = w) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (∑ x : V, (3 - G.degree x)) ≤ 2 →
        ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have smaller : ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < n →
        ∀ (F : SimpleGraph W) [DecidableRel F.Adj], (∑ z : W, (3 - F.degree z)) ≤ 2 →
          ∃ (k : ℕ) (v : W) (c : F.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      intro W fw nw hw
      exact ih _ hw W rfl
    intro V fv nv count G dg d
    by_contra bad
    obtain ⟨r,hr⟩ := G.exists_minimal_degree_vertex
    have minr (x) : G.degree r ≤ G.degree x := hr ▸ G.minDegree_le_degree x
    have pos : 0 < G.degree r := by
      have z := sumAtRoot (fun v => 3 - G.degree v) r
      omega
    obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj r).mp pos
    let U := {z : V // z ≠ r}
    let inhabit : Nonempty U := ⟨⟨u,hu.ne.symm⟩⟩
    let H := G.induce {z | z ≠ r}
    have lt : Fintype.card U < n := by
      rw [← count]
      exact Fintype.card_subtype_lt (x := r) (fun f => f rfl)
    have badH : ¬ ∃ (k : ℕ) (v : U) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
      noInduced r bad
    have large : 3 ≤ ∑ x : U, (3 - H.degree x) := by
      by_contra! low
      exact badH (smaller U lt H (by omega))
    obtain ⟨deg,tight,drop⟩ := tightDeletion G r minr d large
    have many : 1 < (G.neighborFinset r).card := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp many
    have rs := (G.mem_neighborFinset r s).mp hs
    have rt := (G.mem_neighborFinset r t).mp ht
    let a : U := ⟨s,rs.ne.symm⟩
    let b : U := ⟨t,rt.ne.symm⟩
    have ab : a ≠ b := fun e => st (congrArg Subtype.val e)
    let distinct : Nontrivial U := ⟨⟨a,b,ab⟩⟩
    have floorH := noLeaf smaller lt.le H tight badH
    have da : H.degree a = 2 := le_antisymm (drop a rs) (floorH a)
    have db : H.degree b = 2 := le_antisymm (drop b rt) (floorH b)
    have sep : ∀ c, H.Adj a c → ¬ H.Adj b c := by
      intro c ac bc
      exact bad (square st c.property.symm rs.symm rt ac (G.adj_symm bc))
    have full := hereditary smaller lt H badH
    obtain ⟨i,w,p,q,hi,hp,hq,lp,lq,apart⟩ :=
      arms U H floorH tight badH full a b ab da db sep
    exact bad (liftArms r (x := a) (y := b) (w := w) rs rt i hi p q hp hq lp lq apart)

lemma clearPair {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b w : V} (P : Finset (G.Walk a w)) (Q : Finset (G.Walk b w))
    (room : (∑ t : V, (P.filter (fun p => t ≠ w ∧ t ∈ p.support)).card *
          (Q.filter (fun q => t ≠ w ∧ t ∈ q.support)).card) < P.card * Q.card) :
    ∃ p ∈ P, ∃ q ∈ Q, ∀ t, t ∈ p.support → t ∈ q.support → t = w := by
  classical
  let C := fun t : V => (P.filter (fun p => t ≠ w ∧ t ∈ p.support)) ×ˢ
      (Q.filter (fun q => t ≠ w ∧ t ∈ q.support))
  by_contra! allMeet
  have sub : P ×ˢ Q ⊆ univ.biUnion C := by
    intro e he
    obtain ⟨hp,hq⟩ := mem_product.mp he
    obtain ⟨t,tp,tq,tw⟩ := allMeet e.1 hp e.2 hq
    exact mem_biUnion.mpr ⟨t,mem_univ t,mem_product.mpr
      ⟨mem_filter.mpr ⟨hp,tw,tp⟩,mem_filter.mpr ⟨hq,tw,tq⟩⟩⟩
  have bound := le_trans (card_le_card sub) card_biUnion_le
  exact room.not_ge (by simpa only [C,card_product] using bound)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2.H2 := by
  intro contact load V G fv dg r hr hi _ _ _ _
  classical
  let inhabit : Nonempty V := ⟨r⟩
  have d : (∑ x : V, (3 - G.degree x)) ≤ 2 := by
    rw [sum_eq_single r]
    · omega
    · exact fun x _ nx => Nat.sub_eq_zero_of_le (hi x nx)
    · simp
  refine solveSmallDeficit ?_ _ V rfl G d
  intro W fw de F df floorF dF bad full a b ab da db far
  have ex := contact W F floorF dF bad full a b ab da db far
  obtain ⟨hi,hit⟩ := Nat.find_spec ex
  have first := load W F floorF dF bad full a b ab da db far (Nat.find ex) hi hit
  obtain ⟨w,P,Q,pathsP,pathsQ,room⟩ := first
    (fun j hj lt witness => Nat.find_min ex lt ⟨hj,witness⟩)
  obtain ⟨p,hp,q,hq,apart⟩ := clearPair P Q room
  obtain ⟨pp,lp⟩ := (pathsP p).mp hp
  obtain ⟨pq,lq⟩ := (pathsQ q).mp hq
  exact ⟨_,w,p,q,hi,pp,pq,lp,lq,apart⟩

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R3
